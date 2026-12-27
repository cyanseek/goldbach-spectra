"""Check both original prime windows with exact integer comparisons."""
from bisect import bisect_right
from math import isqrt
import json

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def sieve(n):
    flags = bytearray([1])*(n+1)
    flags[:2] = b"\0\0"
    for k in range(2, isqrt(n)+1):
        if flags[k]:
            flags[k*k::k] = bytes(1+(n-k*k)//k)
    return [i for i,f in enumerate(flags) if f]


def check(X=1_000_000):
    primes = sieve(2*X)
    rows = []
    excluded = []
    bad_two = []
    for i in range(4, bisect_right(primes,X)):
        p,x,y,z = primes[i:i+4]
        # For E(2) the upper endpoint equals 1+(x-1)(y-1)/(p-1).
        low = x*y//p
        high = 1+(x-1)*(y-1)//(p-1)
        assert high == (x*y*(p-1)+(x-p)*(y-p))//(p*(p-1))
        assert high <= primes[-1]
        two = primes[bisect_right(primes,low):bisect_right(primes,high)]
        if two:
            bad_two.append([p,two])
        # For E(3), q<r and (p-1)(q-1)(r-1) <= B imply
        # (p-1)(q-1)^2 < B. This stops the q-loop exactly.
        A,B = x*y*z,(x-1)*(y-1)*(z-1)
        ok = True
        j = i+1
        while (p-1)*(primes[j]-1)**2 < B:
            q = primes[j]
            lo = max(q,A//(p*q))
            hi = 1+B//((p-1)*(q-1))
            assert hi <= primes[-1]
            for r in primes[bisect_right(primes,lo):bisect_right(primes,hi)]:
                assert q < r and A < p*q*r and (p-1)*(q-1)*(r-1) <= B
                excluded.append([p,q,r])
                ok = False
            j += 1
        short = 10*(z-p)**3 + 1 < p
        assert not short or ok
        rows.append((p,short,ok))
    assert X == 1_000_000 or X > 100
    bands = []
    for h in range(1, 100):
        if 10*h**3+1 >= X:
            break
        count = sum(1 for p,_,ok in rows if 10*h**3+1 < p and not ok)
        assert h*count <= 3*(X+h)
        bands.append(count)
    print(json.dumps(dict(limit=X, primes_tested=len(rows),
                          short_certificate=sum(a for p,a,b in rows),
                          E2_failures=bad_two, E3_failure_count=sum(not b for p,a,b in rows),
                          witness_count=len(excluded), sample=excluded[:10],
                          last=excluded[-1:] or None, bands=len(bands)), indent=2))


if __name__ == '__main__':
    check()
