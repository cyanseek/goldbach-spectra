# Stable recovery on known coordinates of a dyadic Fourier transform

Let $N$ be a power of two. Use the **unnormalized** Fourier transform
$$
 \widehat y(j)=\sum_{a\in\mathbb Z/N\mathbb Z} y_a e^{2\pi ija/N}.
$$
The following sampling lemma concerns arbitrary complex amplitudes
and adversarial errors, including errors on the unmeasured spatial
coordinates. It will be used in
[the constant-height reconstruction](SparseGaussian.md).

**Theorem.** Suppose $S\subseteq\mathbb Z/N\mathbb Z$ has size $k\ge1$.
Put $l=1+\lfloor\log_2 k\rfloor$. There exists a deterministically
constructible set of at most $4100 k$ Fourier indices and a linear
decoder depending only on $N,S$, with the following property.
Write $y=z+e$, where $z$ is supported on $S$ and $\|e\|_\infty\le E$.
Each selected coefficient of $\widehat y$ may have an additional
complex error of modulus at most $E$. The decoded vector $p$ satisfies
$$
 \boxed{\displaystyle
 \|p-z\|_\infty\le\big(2+256(N/k)l\big)E .}
 \tag{1}
$$
The constants are loose. Selecting the whole transform is permitted
when it fits this budget. All selections below can be made before
seeing the data. There is no probability of failure and the proof
does not require a small total Euclidean norm for $e$.

## 1. A family of short Fourier sums

For a dyadic $m\le N$ and any odd unit $u$ modulo $N$ use
$$
 K_u(a,b)=\left|m^{-1}\sum_{j=0}^{m-1}
         e^{2\pi iju(b-a)/N}\right|^2 .
$$
Each row applied to $y$ uses the same at most $2m-1$ Fourier
coefficients at the indices $u(j-j')$. The absolute sum of the
weights in that computation is at most one, so even repeated
indices and reused measurements cost at most $E$ in each row.
We have $K_u(a,a)=1$, $K_u(a,b)\ge0$. For a uniform odd $u$,
$$
 \mathbb E_u K_u(a,b)\le 2/m\quad (a\ne b). \tag{2}
$$
Indeed let $D$ be the additive order of $b-a$. If $D\mid m$ the
geometric sum vanishes. Otherwise $D>m$, and the phases are indexed
uniformly by the odd residues modulo $D$. Enlarging that average to
twice the average over all residues gives $2/m$ by orthogonality.
Only averaging over a finite family is used in the construction.

## 2. Invariants of elimination

At stage $t$, starting at $t=0$, let $T\subseteq S$ be the remaining
set of size $n>0$. Keep an $N$-by-$n$ matrix $V$ with columns
in $T$, satisfying
$$
 V_{T,T}=I,\qquad \|V\|_{\infty\to\infty}\le1.
$$
The norm here and below is the maximum absolute row sum. Write
$w_a=\sum_i|V_{ia}|\ge1$ for $a\in T$, and $D=\sum_{a\in T} w_a$.
Keep a vector $h_i\ge1$ equal to one on $T$, with $H=\sum_i h_i$.
The bounds maintained will include $D\le k4^{-t}$ and $H\le2N$.

The current vector $p$, computed linearly from previous measurements,
is arranged to satisfy
$$
 y-p=V z_T+e',\qquad |e'_i|\le E h_i . \tag{3}
$$
Initially $T=S$, $V$ inserts coordinates into $S$, all $h_i=1$ and
$p=0$. The updates of $T,V,h$ below do not use $p,y,z$ or measured
values. In particular $h$ is a deterministic majorant.

Put
$$
 m=\text{the least power of two at least }\max(512 k\,2^{-t},\ k/l).
$$
Schedule the first $l$ stages, skipping any after $T$ becomes empty.
If any scheduled $m$ exceeds $N$, use the whole transform from the
outset and apply ordinary inversion. This gives error at most $2E$.
The budget verification in §5 covers this choice. Assume henceforth
that all scheduled $m\le N$.

## 3. Selecting rows and a set to eliminate

For each $u$ use the rows of $K=K_u$ indexed by $T$. Write
$$
 A=KV=I+R,\qquad r_a=\sum_{b\in T}|R_{ab}|,\qquad
 b_a=1+\sum_i K(a,i)h_i.
$$
By (2) and the identity rows of $V$, the expected $r_a$ is at most
$2D/m$. Also $\mathbb E b_a\le 2+2H/m\le4H/m$ since $H\ge N\ge m$.
Consequently we may fix a single $u$ such that
$$
 \sum_{a\in T} w_a r_a < 8D^2/m,\qquad
 \sum_{a\in T} w_a b_a < 8DH/m .                       \tag{4}
$$
For example, the sum of the two left sides divided by $D^2/m$ and
$DH/m$, respectively, has mean at most six. Note $D/m\le 2^{-t}/512$.

Select every index $a$ satisfying
$$
 r_a<1/4,\qquad b_a<B=64H/m .
$$
Call this set $G$, with $J=T\setminus G$. The weight of the
complement satisfies
$$
 \sum_{a\in J}w_a \le
      4\sum_a w_a r_a+B^{-1}\sum_a w_a b_a
      <32D^2/m+D/8. \tag{5}
$$
The finite search for $u$ and the comparisons to choose $G$ are
effective over the real algebraic numbers, since all kernels have
algebraic entries. Equivalently, interval arithmetic can search over
the finite choices of $u,G$ for the strict inequalities in (4), (5)
and the two displayed bounds on $G$. Existence of strict witnesses
suffices even if some rejected index is on a comparison boundary.

The square matrix $A_{GG}$ has inverse $P$ of norm at most $4/3$.
Set $C=P A_{GJ}$. Then $\|C\|_{\infty\to\infty}\le1/3$ and in
fact the absolute row sum in row $a$ of $C$ is at most $r_a$.
This follows from $C=R_{GJ}-R_{GG}C$, using the disjoint column
sets and the bound $\|C\|\le1$.

## 4. Updating the linear decoder and the error bounds

Use the available Fourier coefficients to compute $d_G$ approximating
$(Ky)_G$ with per-entry error at most $E$. Set
$$
 \begin{aligned}
 p'&=p+V_G P\big(d_G-(Kp)_G\big),\\
 V'&=V_J-V_G C,\qquad
 h'=h+|V_G|\,|P|\, b_G .
 \end{aligned}
$$
Subscripts on $V$ select columns, and absolute values of matrices
in the last line are entrywise. Substituting (3) shows
$y-p'=V'z_J+e''$ with $|e''_i|\le E h'_i$. On the rows of $J$,
$V'$ is still the identity and $h'$ is still one. Each row sum of
$|V'|$ is bounded by the corresponding row sum of $|V|$, since the
columns removed have been replaced with row sums at most a third
as large.

Combining (4), (5) and the row estimates for $C$ gives
$$
 D'\le\sum_{a\in J}w_a+\sum_{a\in G}w_a r_a
       < D/8+40D^2/m<D/4 .
$$
To bound $H'$ put $v=|P|b_G$.
We have $\|v\|_\infty\le(4/3)B$, and the identity
$P=I-R_{GG}P$ gives $v_a\le b_a+(4/3)B r_a$. Consequently
$$
 H'\le H+8DH/m+\tfrac43 B\,8D^2/m
       \le(1+2^{-t}/32)H .
$$
For the last inequality use $D/m\le2^{-t}/512$ and $B=64H/m$.
These establish the claimed induction bounds, because initially
$D=k$, $H=N$ and the product of the factors for $H$ is bounded by
$\exp(2/32)<2$. Every remaining column has weight at least one.
Thus after at most $l$ stages the remaining set is empty.

To control the maximum error, fix any ambient row $i$.
The absolute row sum of $V$ at $i$ decreases by at least
$\frac23\sum_{a\in G}|V_{ia}|$ at this stage, by the bound on $C$.
It starts at most one. Hence the sum over all stages of
$\sum_{a\in G}|V_{ia}|$ is at most $3/2$. Since
$B\le128 Nl/k$ at every stage, the increase in $h_i$ over the entire
algorithm is at most
$$
 (3/2)(4/3)\cdot128 Nl/k=256 Nl/k .
$$
At termination (3) controls $y-p$. Adding the original ambient
error gives (1).

## 5. Number of rows and a lower bound

The sum of the scheduled $2m$ is bounded above by
$$
 4\left(512 k\sum_{t\ge0}2^{-t}+k\right)=4100 k .
$$
In the full-transform fallback even the single oversized $m$ exceeds
the number of all Fourier indices. The schedule is determined by $k$.
The chosen slopes and the eliminated sets depend on $S$ but are
independent of every amplitude and measurement error.

For comparison, any fixed set of $M\ge1$ Fourier indices requires
worst-case ambient noise amplification at least $N/M$, even for
nonlinear decoders without measurement error. To see this, choose
$a\in S$ and let $P$ be the orthogonal projection onto the measured
frequencies. Every entry of $P\mathbf1_a$ has modulus at most $M/N$,
where $\mathbf1_a$ is the coordinate vector. The two input signals
$z=\pm\mathbf1_a$ with errors $e=-Pz$ have identical zero
measurements. One output must incur error at least one. Thus at
$M=O(k)$ the theorem is within one logarithmic factor of the
unavoidable $N/k$ scale.

This is a uniform stability argument for known support. It makes no
run-time claim about finding the slopes or forming the linear decoder.

A [stronger obstruction](SparseObstruction.md) uses an explicit known
support containing translates of all small patterns. A growing factor
above $N/k$ is necessary when only $O(k)$ coefficients may be read
and $k=\lfloor N/\log N\rfloor$. For an application to many occupied
positions in the same progression see [BeyondPeriod](BeyondPeriod.md).
