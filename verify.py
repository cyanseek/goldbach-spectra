"""Independent exact numerical checks for the comparison and capacity notes.

Run python -B verify.py with Python 3.10+. Requires only the standard library.
These deterministic finite checks are independent of any proof library, task
catalog, online service or local data. They do not verify a limiting claim.
"""
from __future__ import annotations
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, isqrt, prod


def legendre(n):
    """Rodrigues coefficients in ascending powers of x for P_n(2x-1)."""
    return [(-1)**(n-i) * comb(n, i) * comb(n+i, i) for i in range(n+1)]


def square(a):
    b = [0] * (2*len(a)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(a):
            b[i+j] += x*y
    return b


@lru_cache(None)
def harmonic(m):
    return sum((F(1, k) for k in range(1, m+1)), F(0))


def corr(f):
    """Integral of f times -log(x(1-x))-2, computed monomial by monomial."""
    return sum(a * (F(1, (k+1)**2) + (harmonic(k+1)-2)/(k+1)) for k, a in enumerate(f))


def check_trace():
    assert corr([0, 1, -1]) == F(-1, 18)
    cumulative = F(0)
    for d in range(1, 65):
        j = d-1
        p2 = square(legendre(j))
        assert sum(F(a, i+1) for i, a in enumerate(p2)) * (2*j+1) == 1
        cumulative += (2*j+1)*corr(p2)
        direct = 2*sum(F(1, i+j+1) for i in range(d) for j in range(d))-2*d
        assert cumulative == direct == 4*d*(harmonic(2*d)-harmonic(d))-2*d
        assert sum(2*i*(2*i+1) for i in range(d)) == d*(d-1)*(4*d+1)//3
    print("Exact Hilbert trace, shifted Legendre integrals and harmonic formula agree in dimensions 1..64.")
    print("The product correction equals -1/18.")


def log_bracket(q, n=80):
    """Bound log(q) by truncating 2 atanh((q-1)/(q+1)), with geometric tail."""
    assert q >= 1
    z = F(q-1, q+1)
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*z**(2*n+1)/((2*n+1)*(1-z*z))


def check_constants():
    l2, u2 = log_bracket(2)
    _, u3 = log_bracket(3)
    l10, u10 = log_bracket(10)
    assert F(69, 100) < l2 < u2 < F(7, 10)
    assert u3 < F(11, 10) and F(9, 4) < l10 and u10 < F(231, 100)
    L = F(200)
    assert 1 + u2 + 8/L < 2
    assert (2 + F(1, 2**200)) / (F(1, 8) - u2/L) < 32
    assert L/4 - 1 - 2*u2 >= L/5
    assert 1 + u2 + u3 < 4
    # L(1+L/4)exp(-L/4) and L exp(-L/8) decrease for L>=200, and exp(1)>2.
    assert 2*L*(1+L/4)/2**50 < 1 and 2*L/2**25 < 1
    assert 5*(17+4*32+1) <= 800
    g = 1-F(800, 40000)
    K = 1+u3+F(1, 18)
    assert (K+8/L+F(1, 2**200))/g + F(1, 2**100) < F(9, 4) < l10
    print("All numerical inequalities in the direction bound checked with rational log enclosures.")

    # An explicit artificial symmetric integer grid. No primality assumption.
    N = 2**320
    m = 24000
    Llo, Lhi = 320*l2, 320*u2
    assert m+1 < Llo**2 and Lhi < m+1
    low = [((2*j+1)*N + m)//(2*m) for j in range(m//2)]
    grid = low + [N-k for k in reversed(low)]
    assert 0 < grid[0] and grid[-1] < N and len(set(grid)) == m
    assert all(abs(2*m*k - (2*j+1)*N) <= m for j, k in enumerate(grid))
    assert min(y-x for x, y in zip(grid, grid[3:])) * m > 2*N
    # The continuum regularization error is bounded by 2*((1+delta)*delta + delta*L).
    delta = F(1, N)
    variation = 2*(u3 + 4*u10) + 2*delta  # m < 3*10^4
    clip = (F(1, 2*m)+delta)*variation + F(2, m) + 3*Lhi/m + 2*delta*(1+delta+Lhi)
    assert clip < F(29, 1000) < 8/Lhi
    print("Synthetic counterexample N=2^320, M=24000. Full potential error < 29/1000 < 8/L.")
    print("There are too few nodes for d=M+1, a dimension within [L,L^2].")


def det(matrix):
    a = [list(map(F, row)) for row in matrix]
    ans = F(1)
    for i in range(len(a)):
        r = next((r for r in range(i, len(a)) if a[r][i]), None)
        if r is None:
            return F(0)
        if r != i:
            ans = -ans
            a[r], a[i] = a[i], a[r]
        p = a[i][i]
        ans *= p
        for r in range(i+1, len(a)):
            scale = a[r][i] / p
            for j in range(i+1, len(a)):
                a[r][j] -= scale*a[i][j]
    return ans


def check_finite():
    def prime(x):
        return x > 1 and all(x % d != 0 for d in range(2, isqrt(x)+1))
    tests = 0
    for N in range(4, 258, 2):
        S = [p for p in range(1, N) if prime(p) and prime(N-p)]
        M = len(S)
        assert S == [N-p for p in reversed(S)]
        for d in range(1, 4):
            g = [[sum(p**(i+j) for p in S) for j in range(d)] for i in range(d)]
            v = sum(prod((y-x)**2 for x, y in combinations(T, 2)) for T in combinations(S, d))
            assert det(g) == v
            assert (v > 0) == (d <= M)
            tests += 1
    print(tests, "integer Gram determinants equal direct sums of squared Vandermonde volumes.")
    # On a regular grid of mesh 1/8192 the derivative estimate in Section 4 gives loss <= 2
    # for degree <= 13, since the distance to the nearest grid node is at most 1/16384.
    q = 8192
    assert 4*sum(k*k for k in range(1, 14)) <= q
    T = []
    value = [1]*(q+1)
    volume = 1
    for k in range(14):
        x = max(range(q+1), key=value.__getitem__)
        assert value[x]*4**k >= q**k
        volume *= value[x]**2
        T.append(x)
        assert volume == prod(abs(i-j) for i in T for j in T if i != j)
        assert volume * 4**(k*(k+1)) >= q**(k*(k+1))
        value = [v*abs(x-y) for y, v in enumerate(value)]
    print("Greedy capacity certificate on 8193 grid nodes through dimension 14.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep all checks enabled")
    check_trace()
    check_constants()
    check_finite()
    print("OK")
