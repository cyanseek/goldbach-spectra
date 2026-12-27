"""Independent semiprime witnesses for every p <= 1000 and 1 <= r < p."""
from bisect import bisect_right
from math import isqrt


def sieve(ceiling):
    flags = bytearray([1]) * (ceiling + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, isqrt(ceiling) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(1 + (ceiling - p*p)//p)
    return [n for n, flag in enumerate(flags) if flag]


def test(stop):
    primes = sieve(2 * stop**2)
    def successor(n):
        return primes[bisect_right(primes, n)]

    cases = ties = 0
    examples = []
    for p in primes:
        if p > stop:
            break
        for r in range(1, p):
            q = p if 5*r >= 3*p else successor(r)
            t = successor(p*p//q)
            cost = (q-r)*(t-r)
            assert r < q < t and p*p < q*t and cost <= p*(p-r), (p, r, q, t)
            cases += 1
            if cost == p*(p-r):
                ties += 1
                if len(examples) < 10:
                    examples.append((p,r,q,t))
    return cases, ties, examples


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(test(1000))
