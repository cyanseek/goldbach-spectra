"""Exact finite checks for GapBoundary.md. Uses Python's standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def fourth(M):
    a,b,c,d = M
    return a**4 + 6*a*a*b + 3*b*b + 4*a*c + d


def constants():
    kappa = fourth([F(2,i) for i in range(1,5)])
    rho = 49*F(3,10)**4
    assert kappa < 49 and rho/(1-rho) < F(2,3)
    assert F(1,8)+2*F(5,12) < 1
    print("fourth-moment coefficient",kappa,"rho",rho,"cost ratio",rho/(1-rho))


def finite_probability():
    primes = [3,5,7,11,13,17,19]
    weights = [p.bit_length() for p in primes]
    V = prod(1-F(2,p) for p in primes)
    M = [sum(F(2,p)*v**j for p,v in zip(primes,weights)) for j in range(1,5)]
    masses = []
    moment = F(0)
    for mask in product([0,1],repeat=len(primes)):
        factors = [p for p,b in zip(primes,mask) if b]
        d = prod(factors)
        prob = prod(F(2,p) if b else 1-F(2,p) for p,b in zip(primes,mask))
        U = prod(F(p-2,2) for p in factors)
        assert prob == V/U
        masses.append((d,prob,U))
        moment += prob*sum(v*b for v,b in zip(weights,mask))**4
    assert moment < fourth(M)
    for y in (1,19,100,1000,10000,prod(primes)):
        assert (V*sum(1/F(U) for d,prob,U in masses if d<=y)
                == sum(prob for d,prob,U in masses if d<=y))
    print("128 exact squarefree masses, six truncations and fourth moment OK")


def pairs(q,K):
    X, L = q*K,q//2
    cut = isqrt(isqrt(isqrt(2*X)))
    def candidate(n):
        return all(n%p for p in range(2,cut+1))
    starts = [n for n in range(X//2+1,3*X//4,2)
              if candidate(n) and candidate(n+L)]
    assert starts and all(n+L<=X for n in starts)
    rows = Counter(n%L for n in starts)
    def orbit(a):
        b = pow(a,-1,L)
        return min(a,b,L-a,L-b)
    orbits = {orbit(a) for a in rows}
    energy = sum(v**2 for v in rows.values())
    assert 4*len(orbits)*energy >= len(starts)**2
    # The off-diagonal starts imply the indicated distinct three-position pattern.
    off = 0
    for n in starts:
        for j in range(1,(3*X//4-n)//L+1):
            if candidate(n+j*L) and candidate(n+(j+1)*L):
                assert all(candidate(i) for i in (n,n+L,n+(j+1)*L))
                off += 1
    assert 2*off + len(starts) == energy
    print(f"q={q} K={K} cutoff={cut} starts={len(starts)} "
          f"occupied_rows={len(rows)} orbits={len(orbits)} energy={energy}")


if __name__ == "__main__":
    constants()
    finite_probability()
    for pair in ((4096,3), (32768,8), (65536,12)):
        pairs(*pair)
