# Product approximation by higher finite differences of logarithms

## Statement

Fix an integer $t\ge1$, set $r=t+1$, and fix positive constants $c,K,A$. Write $\ell=\log Y$. Suppose $Y$ is sufficiently large, and

$$
Y^{0.525}\le W\le Y/2.
$$

Let $E$ be any set of at least $cW/\ell$ distinct integers in one of the intervals
$[Y-W,Y)$ and $(Y,Y+W]$. Up to $K\sqrt Y$ elements may be forbidden. No distribution hypothesis on shorter intervals, nor any primality hypothesis, is imposed.

There is a pool of $2m$ available elements of $E$, with $m=O_{c,A,t}(\ell^{2^r})$, and a family of $m$-element subsets $T$ of this pool such that the numbers

$$
u(T)=\sum_{p\in T}\log(p/Y)
$$

have attained minimum $b$ and attained maximum $b+S$, where

$$
S\ge(A+1)W/Y,\qquad |u(T)|\le 2mW/Y.
$$

For $\Delta=O_t(\ell^{r(2^r+1)}Y^{-r})$, every $b\le u<b+S$ admits a choice with $u<u(T)\le u+\Delta$. Every $b<u\le b+S$ admits a choice with $u-\Delta\le u(T)<u$.

In the two-sided version suppose both intervals meet the density hypothesis. Choose $m$ available integers on the lower side as fixed denominators and use the variable family on the upper side as numerators. The logarithms of these ratios have the same span and approximation bounds, now with a positive minimum and maximum at most $3mW/Y$. One can instead choose the variable set on the lower side as denominators and keep the numerators fixed. Negation and translation preserve the two directed approximation statements. In either case the baseline is fixed before selecting a target.

The argument works for $W\ge Y^{1/2+\eta}$ with any fixed $\eta>0$. A variant at $W\ge C\sqrt Y\log Y$ is given below.

## 1. Distinct vertices in a dense integer interval

Let $L$ be an integer with $\lceil\ell^{2^r+1}\rceil\le L\le W$. Throughout the construction only $O_{c,A,t}(\ell^{2^r})$ elements will be reserved. After these and the forbidden elements are removed, at least $cW/(2\ell)$ remain for large $Y$. Partition the original interval into at most $\lceil W/L\rceil\le2W/L$ pieces of length at most $L$. One contains a set $E_0$ of at least $\alpha L/\ell$ remaining elements, with $\alpha=\min(1,c/4)$.

For each $1\le k\le r$ we construct a Hilbert cube

$$
x+\sum_{i\in I}h_i\in E_0\qquad(I\subseteq\{1,\ldots,k\})
$$

with all $2^k$ vertices distinct. Write $\beta_0=\alpha$ and $\beta_{j+1}=\beta_j^2/4$. At stage $j$ we have a set $E_j$ of $M_j\ge\beta_j L/\ell^{2^j}$ base points. Each base point supports all vertices for the first $j$ increments.

Consider the $\binom{M_j}{2}$ pairs of points in $E_j$, with their positive differences. Discard differences less than $M_j/8$. This loses at most $M_j^2/8$ pairs since the points are integers. Also discard every difference expressible as

$$
\sum_{i\le j}\epsilon_i h_i,\qquad \epsilon_i\in\{-1,0,1\}.
$$

There are at most $3^j$ such differences, each occurring at most $M_j$ times. For $M_j\ge 8(3^j+1)$ at least $M_j^2/4$ pairs remain. This size condition holds uniformly in the indicated scales and $j<k$ for large $Y$.

There are only $L$ possible positive differences. Choose a surviving difference $h_{j+1}$ occurring at least $M_j^2/(4L)$ times and set

$$
E_{j+1}=E_j\cap(E_j-h_{j+1}).
$$

Then $|E_{j+1}|\ge\beta_{j+1} L/\ell^{2^{j+1}}$ and
$h_{j+1}\ge\beta_jL/(8\ell^{2^j})$. All vertices remain in $E_0$ by the intersection rule. A collision of an old vertex with one translated by $h_{j+1}$ would express that increment as a forbidden signed sum. Within either copy the previous distinctness holds. Thus the construction continues to $E_k$, which is nonempty. Choose any $x\in E_k$. With $a_k=\prod_{j<k}(\beta_j/8)>0$ we have

$$
a_k\,\frac{L^k}{\ell^{2^k-1}}\le \prod_{i=1}^k h_i\le L^k.
\tag{1}
$$

## 2. Odd and even subsets give a positive increment

Use the $2^{k-1}$ vertices with even $|I|$ as one choice and the $2^{k-1}$ with odd $|I|$ as the other. Passing from even to odd changes the sum of logarithms by

$$
v=\sum_{I\subseteq\{1,\ldots,k\}}(-1)^{|I|+1}
    \log\left(x+\sum_{i\in I}h_i\right).
$$

Indeed the equal cardinalities cancel the normalization by $Y$. To determine the sign, write $D_h f(x)=f(x+h)-f(x)$. Then $v=(-1)^{k-1}D_{h_1}\cdots D_{h_k}\log x$. The fundamental theorem of calculus applied $k$ times gives

$$
v=(k-1)!\int_0^{h_1}\cdots\int_0^{h_k}
   (x+s_1+\cdots+s_k)^{-k}\,ds_k\cdots ds_1 >0.
$$

Every argument of the integrand lies between the smallest and largest vertex, hence in $[Y/2,3Y/2]$. Set

$$
C_k=(k-1)!\,2^k,\qquad
\gamma=\min_{1\le k\le r} \frac{a_k}{3^k},\qquad
U_k(L)=C_k(L/Y)^k.
$$

Using (1) we conclude that every displacement of this order and scale obeys

$$
\frac{\gamma}{\ell^{2^r-1}}\,U_k(L)\le v\le U_k(L).
\tag{2}
$$

This proves positivity at every order, including even orders and the lower interval.

## 3. A finite schedule with no uncovered gaps

Take $L_0=\lceil\ell^{2^r+1}\rceil$, $L_j=2^jL_0$ and $L_J\le W<2L_J$. Use the orders $k=r,r-1,\ldots,1$. Within each order use the scales $L_0,\ldots,L_J$ in increasing order. For each block $(k,L_j)$ reserve

$$
N=\left\lceil\frac{\max(2^r,A+1)}{\gamma}\ell^{2^r-1}\right\rceil
$$

disjoint cubes, always removing every vertex of a chosen cube before constructing the next one. The total number of vertices is
$2m=N(J+1)\sum_{k=1}^r 2^k=O_{c,A,t}(\ell^{2^r})$, which justifies the deletion budget in Section 1.

By (2) each block has total displacement at least $\max(2^r,A+1)U_k(L_j)$. Advancing one scale within an order increases the upper bound by $2^k\le2^r$. At a change of order, $2\le k\le r$, we have

$$
\frac{U_{k-1}(L_0)}{U_k(L_J)}
  =\frac{C_{k-1}}{C_k}\frac{Y L_0^{k-1}}{L_J^k}
  \le\frac{2^k C_{k-1}}{C_k}\frac{Y L_0^{k-1}}{W^k}
  =o(1).
$$

Here the most restrictive power of $Y$ is $Y/W^2$, and $r$ is fixed. Thus, on listing the displacements $v_i$ in this schedule,

$$
0<v_i\le \Delta+\sum_{j<i}v_j,\qquad
\Delta=U_r(L_0).
\tag{3}
$$

The final block alone contributes at least $(A+1)U_1(L_J)\ge(A+1)W/Y$.

We include the argument turning (3) into a strict approximation. Starting from the single subset sum 0, suppose the sums formed so far have maximum $s$. After adding a positive displacement $v\le s+\Delta$, every $0\le u<s+v$ can be strictly exceeded by at most $\Delta$. For $u<s$ use the old property. For $s\le u<v$ use $v$ alone. For $u\ge\max(v,s)$ add $v$ to an old approximation to $u-v$. By induction this proves the claim at the end. Complementation gives the strict lower approximation. Taking none or all realizes the endpoints.

Start every cube at its even choice. Their union has $m$ elements and realizes the baseline $b$. Each subset sum corresponds to changing exactly the selected cubes to their odd choices, with all factors distinct. Since $|\log(p/Y)|\le2W/Y$, the stated bound on the size of each logarithm follows. For the two-sided ratios use $\log((Y+W)/(Y-W))\le3W/Y$ and the disjointness of the two intervals.

## 4. Variant at a logarithmic multiple of the square root

Suppose $C\sqrt Y\log Y\le W\le Y/2$, with fixed $C>4K/c$. Deleting $K\sqrt Y$ elements now costs less than $cW/(4\ell)$ and the additional polylogarithmic budget costs less than the same amount for large $Y$. Keep the scale sequence unchanged for all $k\ge2$. For order one only, begin instead at $L'_0=\lceil 100\ell/\alpha\rceil$, then double up to the last scale at most $W$. At order one the construction only needs $M_0\ge100$ to make the first intersection nonempty. Its lower bound for $|E_1|$ may be below one, but it is strictly positive and the intersection size is an integer. The new transition ratio at $k=2$ is $O_c(Y\ell/W^2)=o(1)$. All transitions with $k\ge3$ still have power savings. The number of blocks remains $O(\ell)$, and the formula for $2m$ is adjusted by using the new number of scales at order one. The precision and total size bounds are unchanged.

## 5. Use in a comparison of records

If a comparison of an order-$t$ arithmetic function gains a positive constant times $V^2/Y^t$ in normalized logarithmic cost, where $V\ge W/Y$, then

$$
\frac{\Delta}{V^2/Y^t}\ll_t
\frac{Y\,\ell^{r(2^r+1)}}{W^2}=o(1)
\qquad (W\ge Y^{1/2+\eta}).
$$

In the square-root variant the same conclusion follows, for example, if
$V\ge (W/Y)\ell^{r(2^r+1)}$. A comparison must independently check this gain and allow room for the baseline $O(mW/Y)$. The logarithmic mesh guarantees that the competitor can strictly exceed the target integer. Its arithmetic advantage requires a separate argument.

The construction here is a paper proof. The finite two-order construction and the general rule (3) for lists of positive increments have Lean proofs in [PrimeSwitch.lean](PrimeSwitch.lean). The higher-order intersections and iterated integral identity are outside that formalization.
