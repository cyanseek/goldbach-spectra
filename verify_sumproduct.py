# SPDX-License-Identifier: Apache-2.0
"""Exact finite collision and local factor checks for PredecessorExpansion.md."""
from collections import Counter
from fractions import Fraction as F
from math import factorial, gcd, isqrt, prod


def constants():
    x = 18*(F(1, 27) + F(1, 36))
    assert x == F(7, 6)
    m = 12
    exp_upper = sum(x**i/factorial(i) for i in range(m))
    exp_upper += x**m/factorial(m)/(1-x/(m+1))
    assert exp_upper < F(13, 4)
    assert 12*F(13, 4)/F(9, 10)**4 < 60
    print('rational upper bound for collision constant', 12*F(13, 4)/F(9, 10)**4)


def factors(n):
    res = Counter()
    for p in range(2, isqrt(n)+1):
        while n % p == 0:
            n //= p
            res[p] += 1
    if n > 1:
        res[n] += 1
    return res


def mu(n):
    f = factors(n)
    return 0 if max(f.values(), default=0) > 1 else (-1)**len(f)


def numerator_sum(n, q):
    # Sum over all primitive b of |b_q(b) c_q(b)|^2 using Ramanujan sums.
    allowed = [r for r in range(q) if gcd((r+1)*(n-r-1), q) == 1]
    m = len(allowed)
    products = Counter(a*b % q for a in allowed for b in allowed)
    counts = Counter()
    for ab, multiplicity in products.items():
        for c in allowed:
            counts[(ab+c) % q] += multiplicity
    assert sum(counts.values()) == m**3
    raw = 0
    for d in range(1, q+1):
        if q % d:
            continue
        residue_counts = Counter()
        for v, val in counts.items():
            residue_counts[v % d] += val
        raw += d*mu(q//d)*sum(val**2 for val in residue_counts.values())
    return F(raw, m**6)


def local(limit=60):
    rows = 0
    for n in range(2, 2*limit+1, 2):
        vals = {q: numerator_sum(n, q) for q in range(1, limit+1)}
        for q, value in vals.items():
            assert value >= 0
            f = factors(q)
            if max(f.values(), default=0) > 1:
                assert value == 0
            else:
                assert value == prod(vals[p] for p in f)
            if f == {q: 1}:
                assert value <= (q-1 if q < 5 else F(18, (q-2)**3))
            rows += 1
    print('primitive sums and factor checks', rows)


def local_support():
    tested = 0
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        for n in range(2, 2*q+1, 2):
            allowed = [r for r in range(q) if gcd((r+1)*(n-r-1), q) == 1]
            m = len(allowed)
            hist = Counter((a*b+c) % q for a in allowed for b in allowed for c in allowed)
            if q == 2:
                assert set(hist) == {0}
            if q == 3:
                assert set(hist) == ({0, 1, 2}, {2}, {0})[n % 3]
            if q >= 5:
                assert len(hist) == q and min(hist.values()) >= (m-1)*(m-2)
            tested += q
    for n in range(2, 61, 2):
        q = 30
        counts = {}
        for d in (1, 2, 3, 5, 6, 10, 15, 30):
            allowed = [r for r in range(d) if gcd((r+1)*(n-r-1), d) == 1]
            vals = Counter((a*b+c) % d for a in allowed for b in allowed for c in allowed)
            counts[d] = [F(d*vals[i], len(allowed)**3) for i in range(d)]
        for i in range(q):
            assert counts[q][i] == prod(counts[d][i % d] for d in (2, 3, 5))
            primitive = {d: sum(mu(d//f)*row[i % f] for f, row in counts.items() if d % f == 0)
                         for d in counts}
            assert sum(primitive.values()) == counts[q][i]
            tested += 1
    print('local support and inversion checks', tested)


def samples():
    prime = lambda p: p >= 2 and all(p % i for i in range(2, isqrt(p)+1))
    small = 0
    for n in range(8, 802, 2):
        full = {x-1 for x in range(2, n) if prime(x) and prime(n-x)}
        s = {a for a in full if n <= 20*a <= 19*n}
        m = len(s)
        if not m:
            continue
        products = Counter(a*b for a in s for b in s)
        counts = Counter()
        for ab, cnt in products.items():
            for c in s:
                counts[ab+c] += cnt
        if n <= 100:
            assert counts == Counter(a*b+c for a in s for b in s for c in s)
        assert sum(counts.values()) == m**3
        collisions = sum(y*y for y in counts.values())
        assert m**6 <= len(counts)*collisions
        if collisions*n*n <= 60*m**6:
            assert n*n <= 60*len(counts)
        admissible = ({0, 2, 4}, {2}, {0})[n % 3]
        assert len(admissible) == (3 if n % 3 == 0 else 1)
        if n >= 100:
            assert all(v % 6 in admissible for v in counts)
        if n in (60, 120, 240, 480, 720):
            print('N, trimmed primes, values, scaled collisions', n, m, len(counts),
                  F(n*n*collisions, m**6))
        small += 1
    print('trimmed nonempty samples', small)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    constants()
    local()
    local_support()
    samples()
    print('OK')
