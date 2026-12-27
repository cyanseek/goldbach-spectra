"""Exact finite checks of the displacement estimate and the record interpretation.

Requires Python 3.10 or later. Uses no network or input files.
"""
from array import array
from bisect import bisect_right
from fractions import Fraction
from math import prod
import json

if not __debug__:
    raise SystemExit("Verification requires assertions.")


def factors(n):
    out = set()
    t = 2
    while t*t <= n:
        if not n % t:
            out.add(t)
            while not n % t:
                n //= t
        t += 1
    if n > 1:
        out.add(n)
    return out


def sieve(limit):
    phi = array("I", range(limit+1))
    for p in range(2, limit+1):
        if phi[p] == p:
            for j in range(p, limit+1, p):
                phi[j] -= phi[j] // p
    return phi


def run(limit=1_000_000):
    # If m has at least k prime factors then phi(m) >= prod(p_i-1, i<=k).
    # Otherwise phi(m)/m >= prod(1-1/p_i, i<=k). Take the first k primes
    # with that first product > limit. These inequalities exclude the entire
    # unsearched tail, including ties. 2*limit covers the comparison Q.
    P, F, p = 1, 1, 1
    while F <= limit:
        p += 1
        if factors(p) == {p}:
            P *= p
            F *= p-1
    end = max(2*limit, limit*P//F)
    assert (end+1)*F > limit*P and F > limit
    phi = sieve(end)
    records = set()
    right_minimum = limit+1
    # For the current candidate n the truncation at limit+1 is immaterial.
    for n in range(end, 0, -1):
        if phi[n] < right_minimum:
            if n <= limit:
                records.add(n)
            right_minimum = phi[n]

    y, base = 1, 1
    T, local, codes = set(), set(), set()
    maxima = dict(distance_over_Y=Fraction(), repeated_over_Y2=Fraction())
    for n in range(1, limit+1):
        while True:
            candidate = y+1
            u = base * (candidate if phi[candidate] == candidate-1 else 1)
            if candidate * u > n:
                break
            if u != base:
                T.add(candidate)
            base, y = u, candidate
        Y = y+1
        assert y*base <= n < Y*u <= Y*Y*base and base == prod(T)
        Q = base * (1 + n//base)
        assert n < Q <= min(end, n+base)
        if phi[n] >= phi[Q]:
            assert n not in records
            continue
        S = factors(n)
        rad = prod(S)
        R = n//rad
        assert rad*R == n
        assert len(S)-len(T) in (0, 1)
        assert R < Y*Y
        assert all(Y < 3*p for p in T-S)
        cost = sum(min(abs(p-Y), Y) for p in S ^ T)
        assert cost < 6*Y
        B = frozenset(p for p in S ^ T if p <= 2*Y)
        far = frozenset(p for p in S if p > 2*Y)
        assert len(far) <= 5 and all(p < Y**3 for p in far)
        assert prod((T ^ B) | far)*R == n
        code = y, R, B, far
        assert code not in codes
        codes.add(code)
        local.add(n)
        maxima["distance_over_Y"] = max(maxima["distance_over_Y"], Fraction(cost,Y))
        maxima["repeated_over_Y2"] = max(maxima["repeated_over_Y2"], Fraction(R,Y*Y))
    assert records <= local
    # Reconstruct the Q*(k) steps independently, by scanning totient fibers.
    K = 1 + max(phi[n] for n in records)
    by_value = [0]*K
    for n in range(1, end+1):
        if phi[n] < K:
            by_value[phi[n]] = n
    seen = set()
    best = 0
    for k in range(2, K+1):
        best = max(best, by_value[k-1])
        seen.add(best)
    assert seen == records
    assert max(by_value[:50]) == 210
    checkpoints = [10**j for j in range(1, 7) if 10**j <= limit]
    return dict(limit=limit, sieve_through=end, comparison_primorial=P,
                totient_at_primorial=F, K=K, Q_at_K=best,
                F_at_limit=len(records), A_at_limit=len(local),
                max_observed={k:str(v) for k,v in maxima.items()},
                counts=[dict(x=x, F=bisect_right(sorted(records), x),
                             A=bisect_right(sorted(local), x)) for x in checkpoints])


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
