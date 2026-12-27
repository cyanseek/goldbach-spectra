# SPDX-License-Identifier: Apache-2.0
"""Deterministic finite checks for Predecessor.md, independent of any task data."""
from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt


def primes(n):
    sieve = bytearray([1]) * (n+1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1+(n-p*p)//p)
    return {p for p, b in enumerate(sieve) if b}


def red(a, b):
    t = gcd(a, b)
    return a//t, b//t


def local():
    nondegenerate = 0
    rows = 0
    for p in sorted(primes(43)):
        for n in range(p):
            bad = 0
            for a, b in product(range(p), repeat=2):
                if (a*b*(a-b)*(n*a+b)*(n*b+a)) % p == 0:
                    bad += 1
                    continue
                ai, bi = pow(a, -1, p), pow(b, -1, p)
                roots = {-ai % p, -bi % p, (n*ai) % p, (n*bi) % p}
                assert len(roots) == (2 if n == p-1 else 3 if n == 0 else 4)
                nondegenerate += 1
            assert bad <= 5*p
            rows += 1
    print('local (prime, n) rows', rows, 'nondegenerate tuples', nondegenerate)


def global_check(stop=800):
    ps = primes(stop)
    totals = Counter()
    for N in range(4, stop+1, 2):
        A = {p-1 for p in ps if N-p in ps}
        n, T = N-1, isqrt(N)
        P, C = defaultdict(list), defaultdict(list)
        lines = Counter()
        for a, b in product(A, repeat=2):
            lines[red(a, b)] += 1
            P[a*b].append((a, b))
            C[a*a+b*b].append((a, b))
        totals['pairs'] += len(A)**2
        for (r, s), count in lines.items():
            assert gcd(r, s) == 1
            assert count == sum(r*t in A and s*t in A for t in range(1, N//max(r, s)+1))
            totals['lines'] += 1
        for bucket in P.values():
            for (a, b), (c, d) in product(bucket, repeat=2):
                if a in (c, d):
                    assert (c, d) in ((a, b), (b, a))
                    continue
                g, h = gcd(a, c), gcd(b, d)
                r, s = red(a, c)
                assert (a, b, c, d) == (r*g, s*h, s*g, r*h)
                assert r != s and g != h and max(r, s)*max(g, h) < N
                totals['product collisions'] += 1
        for bucket in C.values():
            for (a, b), (c, d) in product(bucket, repeat=2):
                if a <= c or (c, d) == (b, a):
                    continue
                assert d > b
                g = gcd(a-c, d-b)
                h = gcd(d+b, a+c)
                u, v = red(a-c, d-b)
                assert u != v and h > g > 0 and h*max(u, v) < 2*N
                assert (2*a, 2*c, 2*d, 2*b) == (h*v+g*u, h*v-g*u, h*u+g*v, h*u-g*v)
                totals['circle collisions'] += 2
        V = {(r, s) for r, s in lines if max(r, s) <= T}
        units = {a for a in range(1, T+1) if gcd(a, n) == 1}
        exceptional = {a for a in A if gcd(a, n) != 1}
        assert all(n-a in ps and n % (n-a) == 0 for a in exceptional)
        assert len(exceptional) <= sum(n % p == 0 for p in ps)
        divisors = {r for a in exceptional for r in range(1, T+1) if a % r == 0}
        assert all((r in units and s in units) or r in divisors or s in divisors for r, s in V)
        assert len(V) <= len(units)**2 + 2*T*len(divisors)
        totals['visible'] += len(V)

        G = max(1, T//2)
        R = Counter()
        diag = 0
        for g in range(G, 2*G+1):
            small = {x//g for x in A if x % g == 0 and x//g in units}
            R.update((a, b) for a, b in product(small, repeat=2) if a != b)
            # A smaller rectangle of tests restricted to the first half.
            if gcd(g, n) == 1:
                m = sum(x % g == 0 and x <= T*g and 2*x < n for x in A)
                assert m <= len(small)
                diag += m*(m-1)
        assert diag <= sum(R.values())
        assert sum(R.values())**2 <= len(R)*sum(r*r for r in R.values())
        assert all(red(a, b) in V for a, b in R)
        if N <= 200:
            for a, b in product(units, repeat=2):
                if a != b:
                    assert R[a, b] == sum(g*a in A and g*b in A for g in range(G, 2*G+1))
        for K in (1, 2, 4):
            B = [p for p in R if gcd(*p) <= K]
            assert len(B) <= K*len({red(*p) for p in B})
        totals['second-moment support'] += len(R)
    assert all(totals[t] > 0 for t in ('product collisions', 'circle collisions', 'second-moment support'))
    print('even targets', stop//2-1)
    for field, n in sorted(totals.items()):
        print(field, n)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    local()
    global_check()
    print('OK')
