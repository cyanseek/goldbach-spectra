# SPDX-License-Identifier: Apache-2.0
"""Small exact checks for Radicals.md."""
from collections import Counter
from math import gcd, prod, isqrt


def primes_of(n):
    assert n > 0
    factors = set()
    for i in range(2, isqrt(n)+1):
        if n % i == 0:
            factors.add(i)
            while n % i == 0:
                n //= i
        if n == 1:
            break
    if n > 1:
        factors.add(n)
    return factors


def split(stop=600):
    ps = [set()] + [primes_of(n) for n in range(1, stop+1)]
    cases = even = 0
    for n in range(2, stop+1):
        for a in range(1, n):
            b = n-a
            if gcd(a, b) != 1:
                continue
            u = 256*(a*a+a*b+b*b)**3
            v = (a*b*n)**2
            g = gcd(u, v)
            assert g & (g-1) == 0
            remaining = prod(p for p in ps[a] | ps[b] | ps[n] if v//g % p == 0)
            assert prod(ps[n]) <= 2*remaining
            assert prod(ps[n]) <= prod(ps[n] | ps[a] | ps[b])
            if a < b:
                c = b-a
                assert gcd(a*b, c) == 1
                common = ps[n] & (ps[a] | ps[b] | ps[c])
                assert common <= {2}
                assert prod(ps[n])*prod(ps[a])*prod(ps[b])*prod(ps[c]) <= \
                       2*prod(ps[n] | ps[a] | ps[b] | ps[c])
                even += int(bool(common))
            cases += 1
    print('coprime splits', cases, 'overlaps at 2', even)


def tuples(limit=600):
    counts = Counter(a*b*c for a in range(1, limit+1) for b in range(1, limit//a+1)
                     if gcd(a, b) == 1 for c in range(1, limit//(a*b)+1) if gcd(a*b, c) == 1)
    for m in range(1, limit+1):
        assert counts[m] == 3**len(primes_of(m))
    print('triples checked', sum(counts.values()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    split()
    tuples()
    print('OK')
