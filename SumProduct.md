# No simultaneous sum and product among sparsely totient integers

*27 December 2026. A complete Lean proof accompanies this note. No claim of priority or external peer review is made.*

Let $\varphi$ be Euler's totient. Call a positive integer $n$ a **record** if $\varphi(t)>\varphi(n)$ for every integer $t>n$. For a totient value $m$, let $N_1(m)$ be the largest positive integer of totient at most $m$, and let $N_1$ be the image of this map. These are precisely the records. The forward implication follows by maximality, and a record $n$ occurs at $m=\varphi(n)$.

**Theorem.** For every pair of positive integers $x,y$,

$$
 \boxed{\ \{x+y,xy\}\not\subseteq N_1.\ }
$$

This gives a negative answer to [Das, Eyyunni and Patil, *Combinatorial properties of sparsely totient numbers*, Question 8, p. 20](https://arxiv.org/pdf/1907.09923#page=20). The question concerns the full set $N_1$. The authors already treated a particular subfamily in their Proposition 4.8. See also the [journal version](https://mathjournals.org/jrms/2020-035-001/2020-035-001-001.html).

[Formal statement and proof](SumProduct.lean) · [Exchange lemma](Exchange.lean) · [Large repeats](RecordOverlap.lean) · [Small missing primes](RecordCases.lean) · [Axiom report](check.log)

## 1. A stronger obstruction

Write $\operatorname{rad}(z)=\prod_{p\mid z}p$ over distinct primes and $R(z)=z/\operatorname{rad}(z)$. We will prove that **no two records** $n,z$ satisfy both

$$
 4z\le n^2,\qquad
 p\mid n,\ p\mid z\quad\Longrightarrow\quad p\mid R(z)
 \quad\text{for all primes }p. \tag{1}
$$

Indeed $n=x+y,\ z=xy$ satisfy (1). If a prime divides both, it divides both $x$ and $y$, so $p^2\mid z$. The size bound follows from $(x-y)^2\ge0$. The repeated factor $D=R(z)$ is the key. Many small primes dividing $D$ force additional primes into $z$, and the size bound then forces some of them into $n$. We derive $D<2310$ and $D\ge2310$ separately.

## 2. An exchange inequality

Suppose $m$ is a record, $p$ is a prime missing from $m$, $d\mid R(m)$ and $S$ is any subset of the primes of $m$. Put $V=\prod_{q\in S}q$. Then

$$
 d\prod_{q\in S}(q-1)<(p-1)
 \left(\left\lfloor\frac{dV}{p}\right\rfloor+1\right). \tag{2}
$$

To see this, replace the factor $dV$ in $m$ by the next multiple of $p$. The resulting integer is larger. The primes of $m$ outside $S$ and the new prime $p$ all divide it. Additional prime divisors can only reduce its totient divided by its size. Cancel the contributions of the retained primes and $R(m)/d$ using $\varphi(m)=R(m)\prod_{q\mid m}(q-1)$. This gives (2), even if some prime in $S$ survives the exchange.

Here are consequences used below.

* With $S$ empty, $R(m)<p(p-1)$. More precisely, if $d\mid R(m)$ and $(p-1)(\lfloor d/p\rfloor+1)\le d$, then $p\mid m$.
* A prime $q\mid m$ satisfies $q<p^2$ and $R(m)(q-p)<p(p-1)$. Use $S=\{q\}$ and $d=1,R(m)$.
* For distinct primes $u,v\mid m$, taking $d=1$ gives $(u-p)(v-p)<2p(p-1)$. In particular at most one prime divisor can be at least $3p$.

The first bound is related to [Masser and Shiu, Lemma 5](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf#page=13). The integer rounding in (2) will matter for the small cases.

## 3. Why the repeat factor cannot be large

Write $P(t)=\prod_{p\le t}p$. The two elementary estimates we need are

$$
 P(t)\ge9(t+1)^2\quad(t\ge16),\qquad
 P(t)\ge(t+1)^6\quad(t\ge48)
$$

for integer $t$. By Bertrand's postulate $P(t)\ge(\lfloor t/2\rfloor+1)P(\lfloor t/2\rfloor)$ for $t\ge2$. This propagates the bounds from $16\le t<32$ and $48\le t<128$, respectively. For the initial ranges use $P(16)\ge9\cdot32^2$ and $P(48)\ge128^6$.

Assume (1) and $D\ge2310$. Set $t=\lfloor\sqrt D\rfloor\ge48$. Every prime $\le t$ divides $z$ by (2). If all primes up to $\lfloor t/3\rfloor$ divided $n$, their product would divide $D$ by (1). But this product is at least $9(\lfloor t/3\rfloor+1)^2\ge(t+1)^2>D$. Some prime $p$ with $3p\le t$ is therefore missing from $n$.

All prime divisors of $n$ absent from $z$ exceed $t$, so there is at most one, say $q$. The common prime divisors have product at most $D$. If $q$ exists then $R(n)(q-p)<p(p-1)\le D$, hence $R(n)q<2D$ since $q\ge3p$. Without $q$ use $R(n)<p(p-1)\le D$. Either way,

$$
 n\le2D^2,\qquad z\ge D P(t)\ge D(t+1)^6>D^4,
$$

contradicting (1). This proves $D<2310$.

## 4. Why the repeat factor must be large

We first list small consequences of (2) for any record $m$. They require no large search.

1. Every record is even, by $d=1$ and $S=\varnothing$ with $p=2$. If 3 is missing, a single prime $q\mid m$ must satisfy $q<9$ and $q-1<2(\lfloor q/3\rfloor+1)$, leaving only 2. Also $2\nmid R(m)$ by (2) with $d=2$. Hence $m\le2$.
2. If 5 is missing, the singleton test leaves only $2,3,7,11$ among primes $q<25$. For $r=R(m)$, $r<20$, $5\nmid r$ and $r<4(\lfloor r/5\rfloor+1)$ imply $r\le11$. If $11\mid m$, then $10r<4(\lfloor11r/5\rfloor+1)$ forces $r=1$. Consequently $m\le798$ and if 7 is missing as well then $m\le66$. The first bound is deliberately loose.
3. If 7 is missing, a prime divisor below 17 must divide 30 or equal 11. There is at most one prime divisor $q\ge17$ since $(17-7)^2>2\cdot7\cdot6$. In its presence $r(q-7)<42$ implies $r\le4,\ rq\le69$. Otherwise $r<42$. Thus $m\le69\cdot330=22770$, and if 11 is missing too, $m\le69\cdot30=2070$.

Apply these tests to records $n,z$ satisfying (1).

**First, $6\mid D$.** Both records are even, so $2\mid D$ and $z\ge4$. Hence $n>2$ as well. Both contain 3, so $6\mid D$.

**Next, $30\mid D$.** Taking $d=6$ forces $7\mid z$. If 5 were absent from $z$, use (2) with $d=6$ and $S=\{7\}$ to obtain $36<36$. Thus $210\mid\operatorname{rad}(z)$, so $z\ge1260$ and $n>66$. If $5\nmid n$ then $7\mid n$ by the second test. This gives $42\mid D$, forcing $43\mid z$ by $d=42$. Now $z\ge42\cdot210\cdot43$ and $n\le798$, impossible. Hence 5 is common.

**Then, $210\mid D$.** With $30\mid D$, using $d=10,30$ forces $11,31\mid z$. Thus $z\ge30\cdot71610$, so $n>2070$. If $7\nmid n$ then $11\mid n$ by the third test. Hence $330\mid D$, forcing all primes through 17 into $z$. We get $z\ge330P(17)$ and $n\le22770$, again impossible. Hence 7 is common.

**Finally, $D\ge2310$.** The following table gives the complete small-prime certificate from (2), with $S$ empty. In every column $d\mid210$ and $(p-1)(\lfloor d/p\rfloor+1)\le d$.

| $p$ | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 31 | 43 | 53 | 71 | 211 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $d$ | 1 | 2 | 210 | 6 | 10 | 210 | 210 | 30 | 42 | 105 | 70 | 210 |

The primes in the table have product $540320041451190$. Therefore $z$ is at least 210 times that large, and $n\ge22P(22)$. It suffices to prove that $n$ contains one of $11,13,17$, for then $D\ge210\cdot11$ by (1).

Apply [the single primorial comparison](SparseTotient.md#2-the-arithmetic-estimate) to $n$ with $y=\max\{j:jP(j)\le n\}\ge22$ and $r=y/(y+1)$. The sum of $r/(1-1/p)-1$ over primes $p\le y$ missing from $n$ is less than $(1+1/y)^2-1$. If all three were missing, their contributions alone would give

$$
 \frac{289}{2760}=
 \sum_{p=11,13,17}\left(\frac{22/23}{1-1/p}-1\right)
 <(1+1/22)^2-1=\frac{45}{484},
$$

which is false. This proves the lower bound, contradicting Section 3.

## 5. Verification and scope

In [SumProduct.lean](SumProduct.lean), `incompatible` rules out (1), `no_sum_product` states the record result, `last_iff` identifies the original image and `question_eight` answers the question directly. The formalization accepts all natural inputs, including zero, since a zero product is excluded automatically. The proof uses kernel-checked finite arithmetic, Bertrand's postulate from Mathlib and the elementary totient estimates in this repository. It needs no prime-distribution conjecture, finite search cutoff for $x,y$, or external numerical data.

Use the [build and audit commands](README.md#reproduce). An additional [independent integer check](verify_sum_product.py) covers the finite inequalities and tests the exchange on small records.
