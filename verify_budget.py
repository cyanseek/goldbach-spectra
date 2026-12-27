"""Independent tests for the short simultaneous quadratic window estimates.

All checks except the explicit DFT comparisons use exact integer/rational arithmetic.
No random generator, file input or external dependency.
"""
from cmath import exp
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, lcm, pi, prod
from itertools import product


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


def tau(r):
    return sum(2-(d*d == r) for d in range(1, isqrt(r)+1) if r % d == 0)


def differences():
    sets = offsets = 0
    for q in range(3, 44, 2):
        if not prime(q):
            continue
        for H in sorted({1, 2, isqrt(q), isqrt(q)+1, q//2, q-1}):
            bound = max((2*tau(i) for i in range(1, (H-1)**2+1)), default=0)
            full = (4*H-3)*(1+2*(H-1)**2//q)*bound
            variance = 0
            for b in range(q):
                sets += 1
                A = {x: (x*x-b) % q for x in range(q) if (x*x-b) % q < H}
                K = len(A)
                variance += (K-H)**2
                assert K <= 2*H
                dif = Counter((y-x) % q for x in A for y in A)
                for h in range(1, q):
                    r = dif[h]
                    if not r:
                        continue
                    Z = []
                    for x, u in A.items():
                        y = (x+h) % q
                        if y in A:
                            v = A[y]
                            Z.append((v-u, u+v))
                            assert ((v-u)**2 - 2*h*h*(2*b+u+v)+h**4) % q == 0
                    assert len({z for z, _ in Z}) == len(Z) == r
                    reps = Counter()
                    for (z, s), (w, t) in product(Z, repeat=2):
                        d = z*z-w*w
                        assert (d-2*h*h*(s-t)) % q == 0
                        reps[d] += 1
                    assert reps[0] <= 2*r
                    assert max((v for d, v in reps.items() if d), default=0) <= bound
                    assert r*r <= 2*r + full
                    offsets += 1
                energy = sum(r*r for r in dif.values())
                assert max(0, energy-3*K*K)**2 <= K**4*full
            assert variance == H*(q-H)
    print('translated square-root sets', sets, 'nonempty offsets', offsets)


def weights():
    tests = 0
    for N in (60, 106, 700, 1024):
        for D in range(1, 26):
            primes = [p for p in range(2, D+1) if prime(p)]
            grid = [d for d in range(1, D+1) if all(d % (p*p) for p in primes)]
            g = lambda d: prod((F(2-(N % p == 0), p) for p in primes if d % p == 0), start=F(1))
            w = {d: prod((g(p)/(1-g(p)) for p in primes if d % p == 0), start=F(1))
                 for d in grid}
            G = sum(w.values())
            sign = {d: (-1)**sum(d % p == 0 for p in primes) for d in grid}
            lam = {d: sign[d]*sum(w[r] for r in grid if r % d == 0)/(g(d)*G) for d in grid}
            assert lam[1] == 1 and all(abs(x) <= 1 for x in lam.values())
            for d in grid:
                assert sum(lam[r]*g(r) for r in grid if r % d == 0) == sign[d]*w[d]/G
            assert sum(lam[d]*lam[e]*g(lcm(d, e)) for d, e in product(grid, repeat=2)) == 1/G
            for x in range(D+1, N-D):
                if prime(x) and prime(N-x):
                    assert sum(lam[d] for d in grid if (x*(N-x)) % d == 0) == 1
            tests += 1
    print('exact Selberg quadratic forms', tests)


def fourth_and_cross():
    # Normalized Fourier coefficients are the only floating-point computations.
    N = 1800
    primes = [q for q in range(21, 42) if prime(q)]
    hats, vals = {}, {}
    for q in primes:
        H = isqrt(q)+1
        A = {a for a in range(q) if (a*(N-a)+3*q//7) % q < H}
        k = len(A)
        f = [int(x in A)*q-k for x in range(q)]
        vals[q] = f
        hats[q] = [sum(f[x]*exp(-2j*pi*u*x/q) for x in range(q))/q**2 for u in range(q)]
        assert abs(hats[q][0]) <= 1.e-12
        r = Counter((x-y) % q for x in A for y in A)
        E = sum(v*v for v in r.values())
        assert abs(sum(abs(z)**4 for z in hats[q])-F(q*E-k**4, q**4)) < 1.e-10
    pairs = 0
    for ell in (1, 2, 3, 6, 10, 12, 20):
        for q, p in product(primes, repeat=2):
            if p >= q:
                continue
            den = p*q
            b = 2 % ell
            n = len(range(b, N, ell))
            real = F(sum(vals[q][x % q]*vals[p][x % p] for x in range(b, N, ell)), den)
            comp = 0j
            seen = set()
            for k in range(-den//2+1, den//2+1):
                if gcd(k, den) != 1:
                    continue
                u, v = k*pow(ell*p, -1, q) % q, k*pow(ell*q, -1, p) % p
                assert (ell*(p*u+q*v)-k) % den == 0 and (u, v) not in seen
                seen.add((u, v))
                prog = (1-exp(2j*pi*k*n/den))/(1-exp(2j*pi*k/den))
                comp += hats[q][u]*hats[p][v]*exp(2j*pi*b*(p*u+q*v)/den)*prog
            assert len(seen) == (q-1)*(p-1) and abs(comp-real) < 1.e-8
            pairs += 1
        for q in primes:
            for k in (1, 7, 12, 24, 60, 121):
                if k % q == 0:
                    continue
                indices = [k*pow(ell*p, -1, q) % q for p in primes if q != p and k % p]
                assert len(indices) == len(set(indices))
    print('DFT comparison at absolute tolerance 1e-8, progression pairs', pairs)


def clipped():
    # Aggregate all shifts by a rational polynomial in the number of hits.
    counts = [1]
    total = 1
    mu = F(0)
    for q in (17, 19, 23, 29, 31, 37, 41, 43):
        H = isqrt(q)+1
        total *= q
        mu += F(H, q)
        counts = [a*(q-H)+b*H for a, b in zip(counts+[0], [0]+counts)]
    assert sum(counts) == total and mu >= F(1, 8)
    moment = lambda r: sum(n*(j-mu)**r for j, n in enumerate(counts))/total
    assert moment(1) == 0 and mu/2 <= moment(2) <= mu and moment(4) <= mu+3*mu**2
    assert moment(2)/(64*mu) >= F(1, 128)
    assert moment(4)/(4096*mu**2) <= F(1, 256)
    for k in range(-64, 65):
        t = F(k, 16)
        assert t*t-t**4 <= t*max(-1, min(1, t))
    print('shift tuples checked by exact counting', total)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    differences()
    weights()
    fourth_and_cross()
    clipped()
    print('OK')
