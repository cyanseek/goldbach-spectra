"""Arithmetic checks for the matched-shift argument. Pure Python 3.10+."""
from cmath import exp
from fractions import Fraction as Q
from math import gcd, pi
from functools import cache
from collections import defaultdict

if not __debug__:
    raise SystemExit("Enable assertions.")


def reduce_poly(a, b):
    """Quotient and remainder, over integers, b monic, low degree first."""
    a = list(a)
    q = [0] * max(0, len(a)+1-len(b))
    assert b[-1] == 1
    while len(a) >= len(b):
        j = len(a) - len(b)
        q[j] = a[-1]
        for k, v in enumerate(b):
            a[j+k] -= v*q[j]
        assert a.pop() == 0
    return q, a


@cache
def cyclo(n):
    p = [-1]+[0]*(n-1)+[1]
    for d in range(1, n):
        if n % d == 0:
            p, rem = reduce_poly(p, cyclo(d))
            assert not any(rem)
    return p


def exact(n, b, N):
    """The full local transform, checked modulo the cyclotomic polynomial."""
    def c(u):
        return -1 if u % n else n-1
    v = [0]*n
    for u in range(n):
        v[-N*u % n] += c(u)*c(u+b)
        if u and (u-N) % n:
            v[u*b % n] -= n
    assert not any(reduce_poly(v, cyclo(n))[1]), (n, b, N)


@cache
def factors(n):
    out = []
    j = 2
    while j*j <= n:
        if n % j == 0:
            out.append(j)
            while n % j == 0:
                n //= j
        j += 1
    if n > 1:
        out.append(n)
    return out


@cache
def cf(n):
    sign, count = 1, n
    for p in factors(n):
        if n % (p*p) == 0:
            return Q(0)
        sign = -sign
        count -= count//p
    return Q(sign, count)


def e(b, d):
    return exp(2j*pi*(b % d)/d)


def direct(P, d, b, N):
    out = defaultdict(complex)
    for r in range(1, P+1):
        if not cf(r):
            continue
        for a in range(r):
            if gcd(a, r) != 1:
                continue
            s = (r*d)//gcd(a*d+b*r, r*d)
            if s <= P and cf(s):
                out[r, s] += float(cf(r)*cf(s))*e(-N*a, r)
    return out


def grouped(P, d, b, N):
    """Compute each order pair separately from the local CRT types."""
    out = defaultdict(complex)
    if not cf(d):
        return out
    types = {(1, 1): 1}
    for p in factors(d):
        a = b*pow(d//p, -1, p) % p
        assert a
        w = e(N*a, p)
        vals = {(1, p): -1/(p-1), (p, 1): -w/(p-1),
                (p, p): (p*int(N % p == 0)-1-w)/(p-1)**2}
        for i in (0, 1):
            assert sum(h[i]*abs(v) for h, v in vals.items()) <= (
                (1+20/p)*(1+int(N % p == 0)))
        types = {(r*u, s*v): x*y for (r, s), x in types.items()
                 for (u, v), y in vals.items()}
    for m in range(1, P+1):
        if gcd(m, d) > 1 or not cf(m):
            continue
        c = cf(m)**2
        for p in factors(m):
            c *= p*int(N % p == 0)-1
        for (h, j), v in types.items():
            if m*max(h, j) <= P:
                out[h*m, j*m] = v*float(c)
    return out


def check():
    count = 0
    for q in range(1, 44):
        for b in range(q):
            for n in range(q):
                exact(q, b, n)
                count += 1
    print("exact cyclotomic identities", count)
    count = pairs = vanish = 0
    for d in range(1, 38):
        for b in sorted({1 % d, (d-1) % d}):
            for N in [2, 6, 2*d, 210, 432, 625_001_627_654]:
                P = 17 + (N+3*d) % 55
                a = direct(P, d, b, N)
                h = grouped(P, d, b, N)
                if not cf(d):
                    assert not a and not h
                    vanish += 1
                for u in a.keys() | h.keys():
                    assert abs(a[u]-h[u]) < 1e-11
                    pairs += 1
                count += 1
    print("twist cases", count, "order pairs", pairs, "zero lifts", vanish)
    for k in range(1, 401):
        left, right = Q(3, 8), Q(5, 8)
        assert (16*k*left).denominator == (16*k*right).denominator == 1
        assert 2*(2*k)*Q(1, 4)/(16*k) == Q(1, 16)
    assert Q(9, 8)*Q(1133955, 4*8388608) > Q(1, 32)
    assert Q(9, 8)*Q(5, 32) == Q(45, 256)
    for J in range(1, 101):
        C = 4*J+6
        assert 3*(2*C+1)+2*(C+2) == 8*C+7
    print("exact phase and threshold checks passed")


if __name__ == "__main__":
    check()
