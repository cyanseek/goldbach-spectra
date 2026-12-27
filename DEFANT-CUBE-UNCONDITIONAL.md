# A uniform bound for repeated prime factors of sparsely Schemmel totient numbers

Let $r\ge1$ be an integer. Denote by $B_r$ the positive integers with
no prime divisor at most $r$. For $n\in B_r$ put
$$
 f(u)=1-\frac ru,\qquad
 \rho(n)=\prod_{\ell\mid n}f(\ell),\qquad S_r(n)=n\rho(n),
$$
where the product runs over distinct primes. Write $n\in F_r$ if
$n\in B_r$ and $S_r(m)>S_r(n)$ for all $m\in B_r$ with $m>n$.
For $n>1$ let $p$ be its largest prime divisor and set
$R=n/\operatorname{rad}(n)$.

**Theorem.** For every $r\ge1$ and $n>1$ in $F_r$,
$$
 \begin{aligned}
 p&\ge 3\cdot10^9\quad\Longrightarrow\quad R<p^2,\\
 &p^3\nmid n\qquad\text{with no lower bound on the largest prime }p.
 \end{aligned}
$$
The second assertion answers
[Defant, *INTEGERS* 15 (2015), A18, Conjecture 2](https://math.colgate.edu/~integers/p18/p18.pdf#page=12),
also numbered [Conjecture 3.2 in the preprint](https://arxiv.org/pdf/1412.3080#page=12).

The proof is unconditional. It uses published explicit prime estimates,
including finite computations, the [bilinear estimate](DEFANT-CUBE.md)
and the [finite integer verification](DEFANT-CUBE.md#the-finite-range).
The three-prime product theorem under RH is unnecessary. The new
argument combines a paper proof with a [Lean reduction](DefantWindow.lean).
A [rational arithmetic check](verify_defant_window.py)
covers the numerical inequalities.

## 1. Reduction to larger orders

For $p\le 3\cdot10^9$ the cited finite verification proves the second
assertion. From now on suppose that
$$
 p\ge 3\cdot10^9,\qquad R\ge p^2,\qquad \lambda=\log p .
$$
It suffices to derive a contradiction. Removing the factor $R$ preserves
the prime support. Thus one can replace $R$ by $sw$ whenever $s>r$ is a
prime absent from $n$ and $w\in B_r$. In particular it is impossible that
$$
 R<sw,\qquad (s-r)w\le R. \tag{1}
$$

We first explain why we may assume
$$
 r\ge23,\qquad \lambda>23\ \Longrightarrow\ r\ge1.18\lambda . \tag{2}
$$
To extend the [bilinear argument](DEFANT-CUBE.md#two-new-primes)
put $\kappa=R/p^2\ge1$. Leave $\operatorname{rad}(n)/p$ fixed and replace
$pR$ by $qq'w$ where $q,q'$ are distinct primes in $(p,5p/4]$.
Since $S_r(n)=R(p-r) S_r(\operatorname{rad}(n)/p)$, the sufficient
interval for $w\in B_r$ becomes
$$
 \frac{\kappa p^3}{qq'}<w\le
 \frac{\kappa p^2(p-r)}{(q-r)(q'-r)} .
$$
For $r\le p/100$ its length exceeds $3\kappa r/8$. In the cited
Fourier proof use the tent of half-width $\kappa\eta$ with
$\eta=3r/16$. The frequency in (4) there becomes $\kappa h/D$.
After division by the mean of the tent, the bound in (5) there uses
$W(\kappa h/D)$ in place of $W(h/D)$, with $W$ as defined there.
The decreasing-function integral bound gains a factor $1/\kappa$.
For $r=1$ the series bound gains a factor $\kappa^{-3/2}$ by
$\sqrt{\kappa h}\operatorname{sinc}^2(\kappa\eta h)
\le(16/9)^2(\kappa h)^{-3/2}$. Thus the sufficient inequality remains
$$
 \frac{0.24\sqrt p}{\log p}>K_r,\qquad K_1=27,\qquad
 K_r=1+2^{\pi(r)}
 \left(\frac{256}{27\sqrt r}+\frac{8192}{729r^2}\right)
 \quad(r\ge2).
$$
It holds for $r\le22$ as in the cited proof. If $\lambda>23$ and
$23\le r<1.18\lambda$, we again have $p>100r$. For $23\le r<37$
the next bounds follow by evaluating $K_r$ at the first integer
of each range and the increasing function $0.24e^{v/2}/v$ at
$v=\max(23,r_{\min}/1.18)$.

| Range of $r$ | Upper bound on $K_r$ | Lower bound on $0.24\sqrt p/\log p$ |
| --- | ---: | ---: |
| $23$ to $28$ | $1025$ | $1030$ |
| $29$ to $30$ | $1818$ | $2120$ |
| $31$ to $36$ | $3513$ | $4628$ |

For $r\ge37$, counting the residue classes $1,5$ modulo $6$ gives
$\pi(r)\le r/3+2$. Hence $K_r<7e^{0.232r}$, whereas
$0.24\sqrt p/\log p>0.28e^{0.423r}/r$. We have
$e^{0.191r}>25r$ at $37$ and the quotient increases thereafter.
This proves (2).

## 2. A missing prime and the available density gain

We record explicit prime estimates in the forms used below. For real
$Z\ge2\cdot10^9$ there are primes $w_-\le Z<w_+$ such that
$$
 \log(Z/w_-),\ \log(w_+/Z)<
 \begin{cases}
 1600/Z,& Z<1.1\cdot10^{10},\\
 1/(28\cdot10^6),&Z\ge1.1\cdot10^{10}.
 \end{cases} \tag{3}
$$
In the first range use the prime gap bound $1476$ from
[Oliveira e Silva, Herzog and Pardi](https://sweet.ua.pt/tos/bib/4.12.html)
and the [prime-gap table](https://sweet.ua.pt/tos/gaps.html).
In the second range
[Ramaré and Saouter, Theorem 3](https://ramare-olivier.github.io/Maths/gap.pdf#page=4)
give a prime in $(x(1-1/28314000),x]$ for $x>10726905041$.
Apply this at $Z$ and at $Z/(1-1/28314000)$.

Let $s$ be the smallest prime exceeding $r$ that does not divide $n$.
It is at most the prime immediately following $p$, so by (3)
$s<1.000001p$. Take $Z=R/s>2.9\cdot10^9$. We may assume $Z\ge r$.
Indeed, $Z<r$ implies $s>p$ and $r>p/2$. Each prime factor of $R$
is in $(p/2,p]$. Three factors with multiplicity would give
$R>(p/2)^3>rs$, while at most two and $R\ge p^2$ force $R=p^2$.
Then (1) holds with $w=p$ since $p<s<p+r$.

Consequently $w_+>r$. If $\log(w_+/Z)\le r/s$ then (1) holds, since
$-\log(1-r/s)>r/s$. This proves
$$
 r/s<10^{-6},\qquad s>6.44\cdot10^8. \tag{4}
$$
For the second inequality, $s\le6.44\cdot10^8$ would give
$Z\ge p^2/s>1.1\cdot10^{10}$ and
$r/s\ge23/(6.44\cdot10^8)=1/(28\cdot10^6)$, again impossible.

## 3. A short interval with both kinds of prime

For $0.99s\le Y\le p$ write
$$
 \begin{aligned}
 L&=\log Y>20.25,\\
 \epsilon&=\min(0.00095,55/\sqrt Y)+0.01/L^2,\qquad W=Y\epsilon,\\
 H&=\min\{ W/40,\ \max(2000,Y/(28\cdot10^6))\}.
 \end{aligned} \tag{5}
$$
In particular $\epsilon<0.001$. We will approximate logarithms to
within $h_0/Y$ over a span at least $H/Y$. The following constants
specify the initial accuracy $h_0$, the spacing bound $A$ and the maximum
number $N$ of independent choices.

| Range | $h_0$ | $A$ | $N$ |
| --- | ---: | ---: | ---: |
| $20.25<L\le23$ | $20$ | $24$ | $120$ |
| $23<L\le25$ | $1.07L$ | $1.07L$ | $140$ |
| $25<L\le30$ | $1.07L$ | $1.07L$ | $350$ |
| $30<L$ | $1.07L$ | $1.07L$ | $\lceil 1.15L^2\rceil$ |

We need the following bounds for the number $M$ of primes in $(Y,Y+W]$.
$$
 M>10L^2,\qquad M-2N-2>\frac{W+H+h_0}{A}. \tag{6}
$$
For $L\le35$ we use
[Büthe, Theorem 2, (1.6) and (1.7)](https://arxiv.org/pdf/1511.02032#page=2).
They give $u-1.95\sqrt u\le\vartheta(u)<u$ in the required range
$1423\le u\le10^{19}$. For $L>35$ use
[Broadbent, Kadiri, Lumley, Ng and Wilk, Theorem 1 and Table 3](https://arxiv.org/pdf/2002.11068#page=5),
which gives $|\vartheta(u)-u|<0.00006u/(\log u)^2$ for $u\ge e^{35}$.
Taking differences and using $\log(Y+W)<L+0.001$ gives
$$
 (L+0.001)M>
 \begin{cases}
 W-2\sqrt Y,& L\le35,\\
 0.987W,& L>35 .
 \end{cases} \tag{7}
$$
In the second line the loss is at most
$0.00006(2.001)Y/L^2<0.013W$.

Here are details of the numerical margins. For $L\le23$ we have
$H=2000$. In the table below $a<L\le b$. The last column is an upper
bound for $(b+0.001)(1+7828/W)$. The first two bounds use the increasing
functions $W$ and $W/\sqrt Y$ at $a$.

| $(a,b]$ | Lower bound for $W$ | Lower bound for $24(1-2\sqrt Y/W)$ | Upper bound |
| --- | ---: | ---: | ---: |
| $(20.25,21]$ | $600000$ | $21.97$ | $21.28$ |
| $(21,22]$ | $1200000$ | $22.60$ | $22.15$ |
| $(22,23]$ | $3200000$ | $23.12$ | $23.06$ |

As $7828=2000+20+24(2\cdot120+2)$ this proves the second
bound of (6) here. For $L>23$, $W\ge55\sqrt Y$, so (7) gives
$AM>1.030W$. We have $H\le0.025W$ and
$$
 A(2N+2)+h_0 < 0.003W .
$$
Indeed $W>5.5\cdot10^6$ for $23<L\le25$ and $W>15\cdot10^6$ for
$25<L\le30$. For $L>30$ the left side is below $2.5L^3$, and
$2.5L^3/(55e^{L/2})<0.001$ by monotonicity. This proves the second
bound of (6) throughout. The first follows since $A\le1.2L$ and
$W/L^3>12$ by monotonicity from $L=20.25$.

Now vary $Y$ from $0.99s$ to $p$, and count how many primes in $(Y,Y+W]$
divide $n$. At the start all the primes do, by the choice of $s$ and (4).
At the end none do. Both endpoints are continuous and strictly increasing
in $Y$, so this right-continuous count has downward jumps of size at most one.
At its first crossing of the continuous function $5L^2$ the count lies
between $5L^2-1$ and $5L^2$. Fix such a $Y$. By (6) there are at least
$5L^2-1$ primes of **each** kind, present and absent. In particular
$s\le Y+W$. We set aside $s,p$ wherever they occur. Since $N<1.16L^2$,
more than $3N$ primes of each kind remain.

## 4. Building the logarithmic choices

First choose disjoint pairs of primes $x_i<y_i$ in this interval,
without regard to which kind they are. Put
$$
 v_i=Y\log(y_i/x_i),\qquad V_j=\sum_{i\le j}v_i,\qquad V_0=0.
$$
As long as $V_j<H$ and $j<N$, set $h=h_0+V_j$. There is a pair
of unused primes with
$$
 h/A\le y-x\le h. \tag{8}
$$
Indeed, when $h\ge A$, partition the original interval into at most
$W/h+1$ pieces of length at most $h$. By (6), even after the deletions
some piece contains more than $h/A$ unused primes. If $1\le h/A\le2$,
two of them suffice by parity. If $h/A>2$, the extreme ones have distance
at least twice the number of gaps, hence greater than $h/A$.

The remaining case is $20\le h<24$ in the first row of the table.
If $m$ unused primes have no gap at most $20$, every gap is at least
$22$. A gap of $22$ changes the residue modulo $3$ from $1$ to $2$.
A change back costs at least $26$, and gaps preserving the residue
are at least $24$. Thus the total length is at least $24(m-1)-2$.
This exceeds $W$ by (6) since $H=2000$. A gap at most $20$ therefore
exists, proving (8) in this case as well.

For each chosen pair we have
$$
 \frac{h_0+V_j}{1.001A}\le v_{j+1}\le h_0+V_j.
$$
The lower bound shows that $V_k\ge H$ for some $k\le N$. Indeed
$$
 h_0\left(\exp\left(\frac{N}{1.001A+1}\right)-1\right)>H \tag{9}
$$
suffices, by $\log(1+z)\ge z/(1+z)$ for $z\ge0$. In the first three
rows the left side exceeds $2300,3700,900000$, respectively, while
$H\le2000,2600,382000$, respectively. In the last row the exponent
exceeds $L$.

The upper bound implies that for any $0\le t<V_k$ some subset of the
$v_i$ has sum in $(t,t+h_0]$. For induction with the last choice $v_j$,
if $t<V_{j-1}$ use the previous choices. If $V_{j-1}\le t<v_j$, use
$v_j$ alone. Otherwise use $v_j$ and apply the previous property at
$t-v_j$. The initial assertion for $V_0=0$ is vacuous.

## 5. Turning arbitrary pairs into changes of the support

A swap removes one prime dividing $\operatorname{rad}(n)$ and inserts
one absent prime. For each pair $x<y$ there are two options. Each option
uses at most one swap, and their multiplicative factors have quotient
$y/x$ in increasing order.

* If both primes are present, choose a fresh absent prime $z$ and use
  $z/y$ or $z/x$.
* If both are absent, choose a fresh present prime $z$ and use $x/z$ or
  $y/z$.
* If $x$ is present and $y$ absent, use $1$ or $y/x$.
* If $y$ is present and $x$ absent, use $x/y$ or $1$.

All auxiliary primes $z$ are in the same interval. They can be chosen
distinctly outside all pairs and away from $s,p$, since each kind had
more than $3N$ members after setting aside $s,p$ and the pairs used at
most $2N$. This is the reason for finding an interval with both kinds
before choosing the pairs.

Let $e^b$ be the product of the smaller options. All products of options
are of the form
$$
 \exp(b+V/Y)
$$
where $V$ ranges over the subset sums in §4. In particular
$|b|\le N\epsilon$, and the choices of $N$ give
$$
 N\epsilon<
 \begin{cases}
 0.117,& L\le23,\\
 0.082,& L>23 .
 \end{cases} \tag{10}
$$
For the first three rows evaluate the decreasing $\epsilon$ at the left
endpoints. In the last row use
$N\epsilon\le1.16(55L^2e^{-L/2}+0.01)$, decreasing for $L>30$.

We choose a prime $w$ just below or at
$$
 B=\frac{R}{s e^b}>0.88p>2\cdot10^9.
$$
Specifically, we claim that
$$
 0\le Y\log(B/w)<H. \tag{11}
$$
By (3) and $Y/B<1/0.88$, we can ensure an upper bound strictly below
$\max(2000,Y/(28\cdot10^6))$. This suffices if that maximum is at most
$W/40$. Otherwise $L>36$, since $W>600000$ and
$W/40\ge Y/(4000L^2)$. Put $a=W/(40Y)$. Then
$\log(Be^{-a})>L-0.13>0.99L>35$. The same estimate of Broadbent et al.
as in (7) gives
$$
 \vartheta(B)-\vartheta(Be^{-a})
 >B\left(1-e^{-a}-\frac{0.000124}{L^2}\right)>0 .
$$
Indeed $1-e^{-a}\ge a/2\ge0.000125/L^2$. This proves (11). We have
$w>r$ by (4), $s<1.000001p$ and $w\ge Be^{-\epsilon/40}$.

Use §4 at $t=Y\log(B/w)$ to choose $V$ with $t<V\le t+h_0$.
Now put
$$
 m=\frac nR\,sw\exp(b+V/Y).
$$
The options in §5 show directly that this is an integer in $B_r$.
All removals are from the distinct prime factors of $n/R$. The final
factor $w$ may coincide with any prime already used. We have
$$
 0<\log(m/n)=\frac{V-t}{Y}\le\frac{h_0}{Y}. \tag{12}
$$

Inserting the missing prime $s$ reduces $\log\rho$ by at least $r/s$.
Each swap increases $\log\rho$ by at most
$$
 \frac{rW}{Y(Y-r)}<1.001\epsilon\frac rY,
$$
by differentiating $\log f$ and using (4). The multiplication by $w$
cannot increase the density. Thus
$$
 \log\frac{\rho(n)}{\rho(m)}
 \ge \frac rY\left(\frac1{1+\epsilon}-1.001N\epsilon\right)
 > \frac{h_0}{Y}. \tag{13}
$$
For $L\le23$ the coefficient of $r/Y$ exceeds $0.881$ and $r\ge23$.
For $L>23$ it exceeds $0.916$ and $r\ge1.18\log p\ge1.18L$.
Both inequalities follow from (2) and (10).

Combining (12) and (13) yields $m>n$ and $S_r(m)<S_r(n)$, contrary
to the definition of $F_r$. This proves the uniform bound for $R$.
Since $p^3\mid n$ would imply $p^2\mid R$, it also completes the
proof of the second assertion.

## 6. Relation to the formal statement

The [Lean proof](DefantWindow.lean) treats the slightly more general
situation in which $d$ is any factor of $n$ whose removal does not
change the prime support. Equivalently $d\mid R$. In the preceding
proof one can replace $R$ throughout by such a $d\ge p^2$. Here are
the details where the distinction matters.

* In §1 keep $c=n/(dp)$ fixed. The identity $S_r(n)=d S_r(pc)$
  still holds. Now $S_r(pc)\ge(p-r)S_r(c)$, which suffices for the
  same comparison, even if $c$ is divisible by $p$.
* In §2 all prime factors of $d$ still belong to $(r,p]$. The two
  options there give the first alternative of `WindowInput`.
  The bilinear comparison in §1 gives the second.
* In §5 a present prime might remain in the support after removing
  one copy from $n/d$. This only decreases the cost incurred by the
  swap, so the bound (13) holds for every choice, before selecting
  the subset. In `Window` take $T=N\epsilon$ for the price bound,
  $u=Y\log(B/w)$ for the offset and the list $(v_k,\ldots,v_1)$.
  The inequalities of §4 are precisely the recursive [chain
  condition](PrimeSwitch.lean). For $L>23$ we use
  $r\ge1.18\lambda\ge1.18L$.

This proves the input `WindowInput 3000000000` on paper.
`repeated_of_windows` proves the resulting bound for $d$ in Lean.
`cube_of_windows` combines it with `FiniteInput` from the earlier
[finite comparison](DefantCube.lean). The Lean files do not prove
the distribution estimates, construct the lists in the window, or
replay the exhaustive computation.

## Verification scope

The large-$p$ argument combines the explicit prime results cited above
with the extended bilinear estimate in §1. The remaining finite range
uses only the previously documented exact integer sieve and comparisons.
The [companion check](verify_defant_window.py) uses the Python standard
library and rational arithmetic with Taylor bounds for the exponential.

~~~sh
python3 verify_defant_window.py
~~~

It checks the numerical margins in this argument. It neither enumerates
record numbers nor checks the published prime estimates themselves.
