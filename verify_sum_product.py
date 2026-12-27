"""Integer cross-check of the finite certificates in SumProduct.md.

Run with Python 3.10+ in the source directory. No third-party packages.
The unbounded assertion is proved separately in Lean.
"""
from itertools import combinations
from math import prod, isqrt
import json

from verify_sparse import factors, sieve


def check():
    def primes(x):
        return [p for p in range(2, x+1) if factors(p) == {p}]

    def P(t):
        return prod(primes(t))

    assert P(16) >= 9 * 32**2 and P(48) >= 128**6
    forced = {2: 1, 3: 2, 5: 210, 7: 6, 11: 10, 13: 210, 17: 210,
              31: 30, 43: 42, 53: 105, 71: 70, 211: 210}
    for p, d in forced.items():
        assert factors(p) == {p} and 210 % d == 0
        assert (p-1)*(1+d//p) <= d
    assert prod(forced) == 540_320_041_451_190
    assert 45*2760 < 289*484
    assert 6*(7-1) == 4*(6*7//5+1)
    assert 66**2 < 4 * 6 * 210
    assert 798**2 < 4 * 42 * 210 * 43
    assert 2070**2 < 4 * 30 * 71610
    assert 22770**2 < 4 * 330 * P(17)
    assert (22*P(22))**2 < 4 * 210 * prod(forced)
    allowed = {p: [q for q in primes(p*p-1)
                   if q != p and q-1 < (p-1)*(q//p+1)] for p in (3, 5, 7)}
    assert allowed == {3: [2], 5: [2, 3, 7, 11], 7: [2, 3, 5, 11, 17, 23, 29]}
    for r in range(1, 20):
        if r % 5 and r < 4*(1+r//5):
            assert r <= 11
            if r*10 < 4*(1+r*11//5):
                assert r == 1
    # This bounded right-to-left scan contains every true record up to L.
    # Certify the tail by the first k prime factors as in verify_sparse.py.
    L = 100_000
    pp = primes(19)
    denominator = prod(p-1 for p in pp)
    assert denominator > L
    end = L*prod(pp)//denominator
    phi = sieve(end)
    records, minimum = [], L+1
    for i in range(end, 0, -1):
        if phi[i] < minimum:
            minimum = phi[i]
            if i <= L:
                records.append(i)
    exchanges = 0
    for n in records:
        s = factors(n)
        R = n//prod(s)
        for p in set(primes(43))-s:
            for d in range(1, R+1):
                if R % d:
                    continue
                for k in range(len(s)+1):
                    for sub in combinations(s, k):
                        assert d*prod(q-1 for q in sub) < (p-1)*(d*prod(sub)//p+1)
                        exchanges += 1
        if 5 not in s:
            assert n <= 798 and (7 in s or n <= 66)
        if 7 not in s:
            assert n <= 22770 and (11 in s or n <= 2070)
    pairs = 0
    for n in records:
        for z in records:
            if 4*z <= n*n:
                assert any(z % (p*p) for p in factors(n) & factors(z))
                disc = n*n-4*z
                assert isqrt(disc)**2 != disc
                pairs += 1
    return dict(limit=L, sieve_through=end, records=len(records),
                exchanges=exchanges, size_eligible_pairs=pairs,
                simultaneous_pairs=0, singleton_options=allowed,
                last_prime_product=prod(forced))


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
