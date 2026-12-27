# Radical bounds uniform in every split of almost all targets

Write $R(n)=\prod_{p\mid n}p$ for positive $n$ and $L=\log X$. The following three questions admit simple simultaneous estimates with a subexponential exceptional fraction. These estimates allow every splitting of a retained target.

**Statement.** For each fixed $\epsilon>0$, outside
$$
 O_\epsilon\left(X\exp\left(-\left(\frac52-\epsilon\right)
                                \sqrt{L\log L}\right)\right)
 \tag{1}
$$
integers $N\in[X,2X]$, the following hold for all positive coprime $a,b$ with $a+b=N$, where $\ell=\log N$.

1. Put $u=256(a^2+ab+b^2)^3$, $v=(abN)^2$, $g=\gcd(u,v)$. Then
   $$
    \log(u/g)\le 6\log R(v/g)+16\sqrt{\ell\log\ell}.
   $$
2. When $a<b$,
   $$
     2\ell\le\log R(abN(b-a))+5\sqrt{\ell\log\ell}.
   $$
3. We have $\ell\le\log R(abN)+\ell^{2/3}$.

The thresholds are those of the [Frey denominator](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-frey-j-denominator), [four marks](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-height-four-marks) and [subpower height](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-height-subpower) questions. Evenness of $N$ is unnecessary here. There is no claim on the worst exceptional targets.

## 1. Counting low radicals with coprime factors

For fixed positive integers $k,d$, the number of ordered, pairwise coprime positive $k$-tuples with product $m\le (2X)^d$ and $R(m)\le Y$ is
$$
 \ll_{k,d} Y\exp\big(O_{k,d}(\sqrt{L/\log L})\big).
 \tag{2}
$$
Each full prime power dividing $m$ goes to just one coordinate. Thus the number of tuples with product $m$ is $k^{\omega(m)}$, where $\omega$ counts the distinct primes. For $0<\sigma<1/4$, positivity bounds the desired count by
$$
 Y(2X)^{d\sigma}
 \prod_p\left(1+\frac{k}{p(p^\sigma-1)}\right).
$$
Put $U=1/\sigma$. For $p>\sqrt U$ the logarithm of this factor is at most $kU/(p\log p)$. Also
$$
 \sum_{p>t}\frac1{p\log p}\ll\frac1{\log t}.
$$
Indeed split at $t,t^2,t^4,\ldots$ and in each range use $\sum_{\sqrt y<p\le y}1/p\le4$, which follows from $\sum_{p\le y}\lfloor y/p\rfloor\log p\le\log(\lfloor y\rfloor!)$. For $p\le\sqrt U$ simply use $O_k(\log U)$ per logarithm. Thus the logarithm of the product is $O_k(U/\log U)$. Taking $U=\sqrt{L\log L}$ proves (2).

## 2. Two exceptional sets suffice

Put $H=\sqrt{L\log L}$. First exclude all $N$ with
$$
 R(N)\le N\exp(-5H/2).
$$
Their number is bounded by (1) using (2) with $k=d=1$. Since $R(N)\le R(abN)$ this gives assertion 3 for sufficiently large $X$. For assertion 1 observe
$$
 a^2+ab+b^2=N^2-ab .
$$
Every prime divisor of $N$ is coprime to $ab$. In particular no odd prime divisor of $N$ divides $u$, and each such prime remains in $v/g$. Thus $R(v/g)\ge R(N)/2$. Also $\log(u/g)\le 6\ell+\log256$. The allowance $16\sqrt{\ell\log\ell}$ exceeds $15H+\log256+6\log2$ for large $X$. This proves assertion 1.

For assertion 2 put $c=b-a>0$. The three entries $a,b,c$ are pairwise coprime. The only prime possibly shared by $N$ and $abc$ is 2, since a prime dividing $N$ and $c$ divides $2a$ and $2b$. Hence
$$
 R(N) R(abc)\le 2R(abNc).
$$
Any violation at a target surviving the first exclusion would force
$$
 R(abc)<2N\exp(-5H/2)\le4X\exp(-5H/2).
$$
Apply (2) with $k=d=3$. Every such ordered triple specifies at most one target $N=a+b$. This proves (1).

More generally the proof works with arbitrary positive exponents $B,C$, giving $R(N)>Ne^{-B}$ and $R(abN(b-a))>\tfrac12 N^2 e^{-B-C}$ simultaneously outside
$$
 O\left(X(e^{-B}+e^{-C})\exp(O(\sqrt{L/\log L}))\right)
$$
targets. The second estimate assumes $a<b$ and coprimality as above. The tuple count uses only unique factorization.

## 3. Finite checks

[Radicals.lean](Radicals.lean) proves the inclusion of primes in the reduced denominator, the resulting bound for $R(N)$, and the restriction on overlap with the difference. [verify_radicals.py](verify_radicals.py) tests the arithmetic divisibilities, possible overlap at 2, and the full-prime-power assignment formula. The upper bounds on exceptional counts are mathematical proofs and are asymptotic.

Original text released under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
