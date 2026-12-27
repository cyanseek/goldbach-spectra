"""Check the square-window certificates and small records independently."""
from bisect import bisect_right
from math import isqrt, prod
from verify_third import sieve

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def check(limit=1_000_000):
    primes = sieve(2 * limit)
    total = covered = three = nmax = 0
    for i in range(2, bisect_right(primes, limit)):
        p = primes[i]
        d = isqrt(2 * (p - 1) - 1)
        assert d*d < 2*(p-1) <= (d+1)**2
        last = bisect_right(primes, p+d) - 1
        assert primes[last] <= p+d < primes[last+1]
        total += last-i
        nmax = max(nmax, last-i)
        if p >= 11:
            covered += last >= i+3
            three += 1
    print("p through", limit, "pairs", total, "max index", nmax,
          "third window", covered, "of", three)
    # Check examples directly *within* a finite range, using elementary
    # totients. Lean is what quantifies over all larger integers.
    bound = 1_000_000
    phi = list(range(bound+1))
    for q in range(2, bound+1):
        if phi[q] == q:
            for j in range(q, bound+1, q):
                phi[j] -= phi[j]//q
    examples = []
    for j, v in enumerate(primes):
        if v > 19:
            break
        P = prod(primes[:j+1])
        for p in primes[2:j]:
            if (v-p)**2 >= 2*(p-1):
                continue
            n = P//p
            if n < bound:
                assert phi[n] < min(phi[n+1:])
                examples.append((p, v, n, phi[n]))
    assert phi[10] == phi[12] == 4
    print("finite checks (p, v, n, phi)", examples)


if __name__ == "__main__":
    check()
