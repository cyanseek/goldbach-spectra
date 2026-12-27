"""Integer and rational cross-checks for PrimeCap.md. No analytic estimate is assumed."""
from fractions import Fraction as Q
from math import gcd, isqrt, prod


def primes(n):
    return [p for p in range(2, n+1) if all(p%d for d in range(2, isqrt(p)+1))]


def compression():
    checked = 0
    for b in (1, 2, 3, 5):
        for t in (1, 2, 3):
            def f(u):
                return 1 - b / Q(u)**t
            for v in range(b+1, 17):
                for x in range(v, 25):
                    for y in range(x, 26):
                        a = f(x)*f(y) - f(v)*f(Q(x*y, v))
                        expected = Q(b, v**t)*(1-Q(v,x)**t)*(1-Q(v,y)**t)
                        assert a == expected >= 0
                        checked += 1
    return checked


def endpoints():
    def phi(n):
        return sum(gcd(n, k) == 1 for k in range(1, n+1))
    assert phi(390) == phi(420) == 96
    tested = 0
    for b in range(1, 13):
        D = prod(primes(b))
        def successor(R):
            return next(k for k in range(R+1, R+D+1) if gcd(k,D) == 1)
        for R in range(1, 1001):
            if gcd(R, D) > 1:
                continue
            s = successor(R)
            assert s <= R+D
            for e in range(1, R+1):
                if R%e == 0:
                    assert s*e <= successor(e)*R
                    tested += 1
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("compression", compression(), "divisor tests", endpoints(), "tie", 96)
