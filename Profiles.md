# Three potential values control two Goldbach statistics

For a finite set $S\subseteq\{1,\ldots,N-1\}$ let $M=|S|$, $L=\log N\ge1$ and $I(u)=u\log u+(1-u)\log(1-u)-1$, with $0\log0=0$. Use the following bound only at the indicated centers $u$.

$$
\left|\sum_{x\in S}\log\bigl(|u-x/N|+1/N\bigr)-M I(u)\right|\le8M/L.
$$

**Pointwise consequences.** At $u=1/2$ alone it gives

$$
\left|\sum_{x\in S}\log\frac{N}{1+|2x-N|}-M\right|\le18M/L.
$$

At $u=0,1$ alone it gives

$$
\left|\sum_{x\in S}\log\frac{N^2}{x(N-x)}-2M\right|\le36M/L.
$$

These estimates also hold for the empty set. They use neither symmetry nor a lower bound on $M$. Substituting the exact set of prime summands of $N$ proves that the [mesoscopic potential conjecture](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-mesoscopic-log-potential) implies both the [Jacobian log conjecture](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-probe-jacobian-log) and the [log-product profile conjecture](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-probe-log-product-profile). The three exact statements occur in [Profiles.lean](Profiles.lean). The first conjecture remains a hypothesis for an all-even theorem.

## Why the shift can be removed

For $1\le t\le N-1$, put $z=\log((t+1)/N)\le0$, $b=\log(N/t)$ and $d=b+z=\log(1+1/t)$. Since $0\le d\le 1/t\le1$ and $\log(t+1)\le t$,

$$
0\le dL=d(\log(t+1)-z)\le1-z.
$$

Write $A=\sum z$ and $B=\sum b$. From $|A+M|\le8M/L$ we get $M-A\le10M$, whence $0\le A+B\le10M/L$. Subtracting $A+M$ gives $|B-M|\le18M/L$.

For the midpoint choose $t=1+|2x-N|$. The equality $I(1/2)=-1-\log2$ absorbs the factor of 2 in $(t+1)/N=2(|1/2-x/N|+1/N)$. For the endpoints take $t=x$ and $t=N-x$ separately and add the results. These substitutions explicitly account for the shift by one even when $x=N/2$.

## Reproduce

Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From a project with this manifest run

```sh
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 Profiles.lean
```

The six arithmetic and finite-set lemmas, one threshold lemma and two task implications have only `propext`, `Classical.choice` and `Quot.sound` in their axiom reports. In particular, `Potential.jacobian` and `Potential.product` take the potential premise explicitly.

| UTF-8 statement | SHA-256 |
| --- | --- |
| `potentialPrompt` | `9b923314d76caabfcb855120d77f682e7be6345b8e2568995b217ce4e74d32e2` |
| `jacobianPrompt` | `fa960977171ee0a619463312921916b41b5352b5aca3046631318be74e7bdada` |
| `productPrompt` | `5a1a2e7defc12e5e0924e8e5e108fac0d45ee1e1f5192d6b220b55bb2b9c233b` |

Original code and text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
