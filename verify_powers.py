"""Exact arithmetic for reflection power data. Python 3.10+, no external modules."""

from itertools import combinations
from math import comb, gcd, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def rep(n):
    q, r = 2*n, n//4
    tau, u = n-1, n+1
    assert n >= 8 and n & (n-1) == 0 and pow(5, r, q) == u
    table = {}
    for i in range(r):
        w = pow(5, i, q)
        x = w % n
        sig = 1 if w < n else -1
        assert x*tau % q == n-x
        table[x] = (i, sig, 0)
        table[n-x] = (i, sig, 1)
    assert set(table) == set(range(1, n, 2))
    return table


def energy(c):
    """Coefficients of A(z) A(z^-1) reduced modulo z^r + 1."""
    terms = [(i, x) for i, x in enumerate(c) if x]
    result = [0]*len(c)
    for i, x in terms:
        for j, y in terms:
            result[i-j] += x*y*(1 if i >= j else -1)
    return result


def coeff(n, table, support, parity):
    c = [0]*(n//4)
    for x in support:
        i, sig, s = table[x]
        c[i] += sig * parity**s
    return c


def two(n, table, support):
    q = sum(n-x in support for x in support)
    e = [energy(coeff(n, table, support, parity))[0] for parity in (1, -1)]
    assert e == [len(support)+q, len(support)-q]
    return q


def counts():
    samples = 0
    for n in (8, 16, 32):
        table = rep(n)
        for j in range(len(table)+1):
            for support in combinations(table, j):
                two(n, table, set(support))
                samples += 1
    print("all binary supports at 8,16,32", samples)
    for s in range(3, 15):
        n = 2**s
        support = {p for p in range(3, n, 2) if prime(p)}
        q = two(n, rep(n), support)
        assert q == sum(prime(p) and prime(n-p) for p in range(2, n))
        print("prime row", n, len(support), q)


def one_fails(n):
    # Rows for all primitive characters taking +1 at tau.
    # The change of primitive root acts by Galois conjugacy.
    q = 2*n
    w = 1+n//8
    points = [pow(w, i, q) % n for i in range(8)]
    assert len({a for x in points for a in (x, n-x)}) == 16
    assert pow(w, 8, q) == n+1
    x, y = {
        32: ("01110101", "01000002"),
        64: ("01011101", "00201000"),
    }.get(n, ("10101011", "02010000"))
    table = rep(n)

    def signal(t):
        return {a for p, u in zip(points, t) for a in (p, n-p)[:int(u)]}

    A, B = signal(x), signal(y)
    assert len(A) == 5 and len(B) == 3
    assert two(n, table, A) == 0 and two(n, table, B) == 2
    a = energy(coeff(n, table, A, 1))
    b = energy(coeff(n, table, B, 1))
    assert a == b
    # If chi(tau)=-1 a reflected pair is invisible.
    assert not any(coeff(n, table, {1, n-1}, -1))
    # If chi(tau)=chi(u)=+1, the row is a DFT on r orbits.
    # For every nontrivial frequency cancel two double orbits exactly.
    r = n//4
    for j in range(1, r):
        v = r//(2*gcd(r, j))
        assert 0 < v < r and j*v % r == r//2


def pack():
    # A separating left support for every ordered pair of right supports.
    checks = 0
    for r in range(2, 11):
        for k in range(1, min(4, r//2)+1):
            subsets = [set(u) for u in combinations(range(r), k)]
            assert len(subsets) == comb(r, k)
            for a in range(k, r-k+1):
                for U in subsets:
                    for V in subsets:
                        if U == V:
                            continue
                        x = min(V-U)
                        L = {x} | set(sorted(set(range(r))-U-{x})[:a-1])
                        assert len(L) == a and not L & U and L & V
                        checks += 1
    print("separating left supports", checks)


def rank(rows):
    """Fraction-free rational row rank."""
    pivots = {}
    for v in rows:
        for i in range(len(v)):
            x = v[i]
            if x == 0:
                continue
            if i not in pivots:
                pivots[i] = v
                break
            w = pivots[i]
            v = [a*w[i] - b*x for a, b in zip(v, w)]
            g = gcd(*v)
            if g > 1:
                v = [a//g for a in v]
    return len(pivots)


def cyclic_derivative(n):
    # Autocorrelation coordinates, without numerical Fourier matrices.
    q = 2*n
    G = [x for x in range(q) if gcd(x, q) == 1]
    S = [x for x in G if x < n]
    T = [x for x in G if 2*x < 3*n]
    real, complex_rows = [], []
    h = n+1
    R = {x: 1 + (79*x**5+47*x+111) % 10007 for x in T}
    # At f = delta_1 + 2i delta_h, vary the real and imaginary
    # coordinates on S. C(g) = sum_z f(gz) conj(f(z)).
    def f(x):
        return 1 if x == 1 else 2j if x == h else 0

    for a in G:
        b = pow(a, -1, q)
        if b < a:
            continue
        real.append([R.get(a*x % q, 0)+R.get(b*x % q, 0) for x in T])
        row = [s*f(b*x % q).conjugate() + s.conjugate()*f(a*x % q)
               for s in (1, 1j) for x in S]
        # Entries are small Gaussian integers, with no rounding.
        assert all(abs(z.real) <= 4 and abs(z.imag) <= 4 and
                   z == complex(int(z.real), int(z.imag)) for z in row)
        complex_rows.append([int(z.real) for z in row])
        if a != b:
            complex_rows.append([int(z.imag) for z in row])
    assert rank(complex_rows) == len(G)
    if n % 8 == 0:
        assert rank(real) == len(real)
    return len(G), len(real)


if __name__ == "__main__":
    counts()
    for s in range(5, 15):
        one_fails(2**s)
    print("identical one-power data and different existence decisions", 10)
    pack()
    tests = [cyclic_derivative(n) for n in range(4, 130, 2)]
    print("Jacobian ranks checked, complex and real", len(tests), 16)
    print("OK")
