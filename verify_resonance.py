"""Exact finite cross-checks for Resonance.md. Run with Python 3.10+."""
from fractions import Fraction as F
from math import gcd, isqrt, prod


def primes(bound):
    out = []
    for n in range(2, bound+1):
        if all(n % p for p in out if p*p <= n):
            out.append(n)
    return out


def w2(p):
    return F(p**3 * (2*p-3), (p-1)**4)


def local_test():
    """Direct group-ring squares of the unnormalized local Fourier sum."""
    cases = 0
    for p in primes(47)[1:]:
        units = list(range(1, p))
        for a in units:
            coeff = [0]*p
            for t in range(p):
                # For this residue, allowed u excludes 0 and t.
                phases = [(a*u) % p for u in units if u != t]
                for j in phases:
                    for k in phases:
                        coeff[(j-k) % p] += 1
                # The excluded residues give the negative of 'raw' in Lean.
                excluded = {0, (a*t) % p}
                assert sorted(phases + list(excluded)) == list(range(p))
            # The sum of the nonconstant powers of a primitive pth root is -1.
            assert len(set(coeff[1:])) == 1
            assert coeff[0]-coeff[1] == 2*p-3
            average = F(coeff[0]-coeff[1], p) * F(p, (p-1)**2)**2
            assert average*p**2 == w2(p)
            cases += 1
    return cases


def envelope_test():
    bound = 5001
    ps = primes(bound)[1:]
    assert all(F(2) < w2(p) <= F(81, 16) for p in ps)
    assert all(w2(a) > w2(b) for a, b in zip(ps, ps[1:]))
    steps = [(1, F(1))]
    for p in ps:
        q, h = steps[-1]
        if p*q > bound:
            break
        steps.append((p*q, h*w2(p)))
    cases = 0
    for q in range(1, bound+1, 2):
        factors = [p for p in ps if q % p == 0]
        if prod(factors) != q:
            continue
        weight = prod(map(w2, factors), start=F(1))
        # For q fixed the ratio is nondecreasing between jumps of H.
        # Check the left limits at jumps as well as the last endpoint.
        for i, (m, h) in enumerate(steps):
            end = steps[i+1][0] if i+1 < len(steps) else bound
            assert weight * min(1, F(end, q))**2 <= F(81, 16)*h
            cases += 1
    return cases


def nearby_test():
    cases = 0
    for x in [16, 17, 100, 255, 256, 625, 4096, 10**6, 10**12, 10**50, 10**300]:
        lower = isqrt(16*x-1)+1
        assert lower**2 >= 16*x > (lower-1)**2
        ps = primes(1000)[1:]
        jumps = [1]
        for p in ps:
            jumps.append(jumps[-1]*p)
            if jumps[-1]*lower > x:
                break
        assert jumps[-1]*lower > x
        tests = {lower, x, x-1}
        tests.update(range(lower, min(x+1, lower+1000)))
        tests.update(x//n+i for n in jumps for i in (-1, 0, 1))
        for bound in sorted(t for t in tests if lower <= t <= x):
            q = max(q for q in jumps if q*bound <= x)
            assert 16*q <= bound
            r = q % 4
            b = r + 4*((bound+1-q*r)//(4*q))
            d = q*b-1
            assert gcd(b, d) == 1 and d % 4 == 0
            assert 3*bound < 4*d <= 4*bound and d+4*q > bound
            delta = F(b, d)-F(1, q)
            assert delta == F(1, d*q)
            assert d*q <= x and F(d*q, 4)*delta == F(1, 4)
            # The shift u -> u+d/2 permutes the local admissible set.
            # For b odd it negates the complex phase.
            assert b % 2 == 1 and (b*(d//2)) % d == d//2
            if d <= 100:
                for n in range(0, d, 2):
                    good = {u for u in range(d) if gcd(u*(n-u), d) == 1}
                    assert good and {(u+d//2) % d for u in good} == good
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    print("Local Fourier squares:", local_test())
    print("Envelope intervals:", envelope_test())
    print("Nearby rational pairs:", nearby_test())
