# SPDX-License-Identifier: Apache-2.0
"""Finite examples for Kac.md, using only the standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import cos, exp, gcd, isqrt, log, prod, sqrt


def indicator(shift, side, p, n):
    return (-shift if side == 0 else n+shift) % p


def crt_moments():
    primes = (7, 11, 13)
    m = prod(primes)
    cases = 0
    checks = 0
    for n in (8, 10, 12, 16, 26, 72):
        for positions in (
            ((-1, 0), (-1, 0)),
            ((-1, 1), (1, 1), (-1, 0)),
            ((-1, 0), (-1, 0), (-1, 1), (2, 1)),
        ):
            brute = sum(prod(sum(u % p == indicator(h, side, p, n) for p in primes)
                             for h, side in positions) for u in range(m))
            model = indep = corrected = F()
            for tup in product(primes, repeat=len(positions)):
                labels = {(p, h, side) for p, (h, side) in zip(tup, positions)}
                rows = {p: {indicator(h, side, p, n) for q, h, side in labels if q == p}
                        for p in set(tup)}
                compatible = all(len(r) == 1 for r in rows.values())
                prob = F(int(compatible), prod(rows))
                independent = F(1, prod(p for p, h, side in labels))
                if all(sum(q == p for q, h, side in labels) == 1 for p in rows):
                    assert prob == independent
                if prob > independent:
                    assert any((n+h+k) % p == 0 for p, h, i in labels for q, k, j in labels
                               if p == q and i == 0 and j == 1)
                model += prob
                indep += independent
                factor = prod(F(p, p-1) for p, side in {(p, side) for p, h, side in labels})
                corrected += prob*factor
                checks += 1
            assert model*m == brute
            assert model <= corrected <= model * max(F(p, p-1) for p in primes)**len(positions)
            assert indep > 0
            cases += 1
    print('CRT moments', cases, 'prime assignments', checks)


def local_model():
    W, D = 2*3*5, 7*11
    C = F(W, sum(gcd(i, W) == 1 for i in range(W)))
    rows = 0
    for n in range(0, W, 2):
        density = C*C*prod(F(p-2+(n % p == 0), p) for p in (2, 3, 5))
        hist = Counter(x % D for x in range(W*D) if gcd(x*(n-x), W) == 1)
        assert all(F(hist[a], W)*C*C == density for a in range(D))
        rows += D
    print('sieve density rows', rows)


def example(n=2**20):
    p = bytearray([1])*(n+1)
    p[:2] = b'\0\0'
    for i in range(2, isqrt(n)+1):
        if p[i]:
            p[i*i::i] = bytes((n-i*i)//i+1)
    factors = bytearray(n+1)
    for i, b in enumerate(p):
        if b:
            u = i
            while u <= n:
                for x in range(u, n+1, u):
                    factors[x] += 1
                u *= i
    d = Counter(factors[x-1]-factors[n-x-1] for x in range(2, n-1) if p[x] and p[n-x])
    assert all(d[j] == d[-j] for j in d)
    sample = sum(d.values())
    print('N', n, 'pairs', sample)
    for t in (0, 0.5, 1, 1.5, 2):
        avg = sum(v*cos(t*j/sqrt(2*log(log(n)))) for j, v in sorted(d.items()))/sample
        print('t, observed, limiting reference', t, round(avg, 8), round(exp(-t*t/2), 8))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    crt_moments()
    local_model()
    example()
    print('OK')
