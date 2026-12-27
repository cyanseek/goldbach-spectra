"""Exact finite instance of the matching lower bound for the comparison set.

The common factor P0 is the product of all primes below Y except M.
We compare n/P0, Q/P0, phi(n)/phi(P0), and phi(Q)/phi(P0) directly.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt, prod


def require(ok):
    if not ok:
        raise ArithmeticError("comparison failed")


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factors(n):
    out = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def main():
    k, left, H = 8, 300000, 375
    primes = [p for p in range(left, left+H+1) if prime(p)]
    require(len(primes) >= 3*k+1)
    M, Y, pool = primes[:k], primes[k], primes[k+1:3*k+1]
    require(Y >= 100 and k >= 8 and 10*H <= Y and 100*k*H <= Y)
    m = prod(M)
    dm = prod(p-1 for p in M)
    seen = set()
    repeats = set()
    for E in combinations(pool, k):
        e = prod(E)
        eps = Fraction(e-m, m)
        require(k <= Y*eps and 40*eps < 1)
        a = 2*((Y*eps+1)//2) + 1
        R = 2*(a//(2*eps)+1)
        n0 = R*e
        B = n0//m+1
        q0 = B*m
        require(B == R+a+1 and B%2 == R%2 == 0)
        require(Y < R < B and 5*B < 8*Y)
        require((Y-1)*m <= n0 < 2*Y*m < Y**2*m)
        require(q0 > n0 and 2*(q0-n0) > m)
        if (R,B) not in repeats:
            require(all(p < Y and p not in M for p in factors(R)+factors(B)))
            repeats.add((R,B))
        # Every prime factor of R and B divides P0, none of the primes in
        # E or M does. Thus these are the exact totients divided by phi(P0).
        phi_n0 = R*prod(p-1 for p in E)
        phi_q0 = B*dm
        require(phi_n0 < phi_q0 and n0 not in seen)
        seen.add(n0)
    require(len(seen) == comb(2*k,k) >= 2**k)
    print(f"interval = [{left}, {left+H}], Y = {Y}, k = {k}")
    print(f"{len(seen)} distinct n passed the strict comparison")
    print(f"{len(repeats)} distinct pairs of even multipliers")


if __name__ == "__main__":
    main()
