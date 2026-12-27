"""Exact independent checks of LocalRank.md, Python 3.10+, standard library.

All roots of unity are handled as powers of one formal root. A polynomial
vanishes there exactly when division by its cyclotomic polynomial is exact.
No data files, task catalog, network requests or floating-point arithmetic.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def prime_divisors(n):
    return [p for p in range(2, n+1) if n % p == 0 and prime(p)]


def units(n):
    return [x for x in range(1, n) if gcd(x, n) == 1]


def characters(n):
    """All characters of the units, by adjoining one generator at a time."""
    U = units(n)
    chars = [{1:F(0)}]
    for x in U:
        if x in chars[0]:
            continue
        powers = [1]
        u = x
        while u not in chars[0]:
            powers.append(u)
            u = (u*x) % n
        d = len(powers)
        new = []
        for char in chars:
            for j in range(d):
                angle = (j+char[u])/d
                new.append({(a*t) % n:(b+k*angle) % 1
                            for a, b in char.items() for k, t in enumerate(powers)})
        chars = new
    assert len(chars) == len(U) and all(len(c) == len(U) for c in chars)
    def expnum(b):
        z = len(U)*b
        assert z.denominator == 1
        return int(z)
    return [{x:expnum(y) for x, y in c.items()} for c in chars]


def divmod_monic(num, den):
    a = list(num)
    q = [0]*max(1, len(a)-len(den)+1)
    while len(a) >= len(den):
        shift, t = len(a)-len(den), a[-1]
        q[shift] = t
        if t:
            for j, v in enumerate(den):
                a[shift+j] -= t*v
        assert a.pop() == 0
    return q, a


@lru_cache(None)
def cyclo(n):
    p = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            p, r = divmod_monic(p, cyclo(d))
            assert not any(r)
    return tuple(p)


def collapse(terms, modulus):
    p = [0]*modulus
    for k, v in terms.items():
        p[k % modulus] += v
    _, r = divmod_monic(p, cyclo(modulus))
    return {i:v for i, v in enumerate(r) if v}


def detgram(order, columns, rows):
    """det(t I + A* A), with unnormalized A supplied as phase exponents."""
    A = [[collapse(Counter((r[y]-r[x]) % order for r in rows), order)
          for y in columns] for x in columns]
    # Subset expansion of the determinant with exact polynomial coefficients.
    dp = {0:{(0, 0):1}}
    for i in range(len(columns)):
        nxt = {}
        for mask, prev in dp.items():
            for j in range(len(columns)):
                if (mask >> j) & 1:
                    continue
                sign = (-1)**((mask >> (j+1)).bit_count())
                dest = nxt.setdefault(mask | (1 << j), Counter())
                for (t, k), v in prev.items():
                    if v:
                        if i == j:
                            dest[t+1, k] += sign*v
                        for exp, a in A[i][j].items():
                            dest[t, (k+exp) % order] += sign*a*v
        dp = nxt
    coeffs = next(iter(dp.values()))
    result = {}
    for t in range(len(columns)+1):
        poly = collapse({k:v for (e,k),v in coeffs.items() if e == t}, order)
        if poly:
            result[t] = poly
    assert result[len(columns)] == {0:1}
    return result


def central(n):
    return [x for x in units(n) if 3*n < 8*x < 5*n and prime(x)]


def setup(n, gen):
    """Odd character blocks from the restriction of ratios to the generator."""
    phi = len(units(n))
    odd = [c for c in characters(n) if c[n-1] == phi//2]
    assert 2*len(odd) == phi
    canon = lambda x:min(x % n, (-x) % n)
    H = {canon(x) for x in units(n)}
    B = {1}
    u = gen
    while canon(u) != 1:
        B.add(canon(u))
        u = u*gen % n
    s = len(B)
    Q = len(H)//s
    coset = {x:min(canon(x*b) for b in B) for x in H}
    assert len(set(coset.values())) == Q
    blocks = [[] for _ in range(s)]
    for chi in odd:
        j, rem = divmod(((chi[gen]-odd[0][gen]) % phi)*s, phi)
        assert rem == 0
        blocks[j].append(chi)
    assert all(len(b) == Q for b in blocks)
    P = central(n)
    occupied = {canon(x) for x in P}
    counts = Counter(coset[x] for x in occupied)
    pairs = sum(n-x in P and x < n-x for x in P)
    assert pairs == len(P)-len(occupied)
    return phi, P, blocks, Q, counts, pairs


def check_restriction():
    tests = 0
    losing = 0
    for n in [*range(6, 82, 2), 90, 98, 100, 110, 114, 120, 122]:
        # A cyclic kernel for each proper prime-index reduction, plus an
        # additional cyclic subgroup tested independently of the prime factors.
        canon = lambda x:min(x % n, (-x) % n)
        H = sorted({canon(x) for x in units(n)})
        plans = [(H[-1], None)]
        for p in prime_divisors(n):
            if p == 2 or n//p <= 2:
                continue
            K = {x for x in H if x % (n//p) in [1,n//p-1]}
            def generates(x):
                return {canon(pow(x,j,n)) for j in range(len(K))} == K
            g = next(x for x in sorted(K) if generates(x))
            plans.append((g,p))
        for gen, p in plans:
            phi, P, blocks, q, a, r = setup(n,gen)
            s = len(blocks)
            if p is not None:
                assert max(a.values(), default=0) <= (p+3)//4 < s
            threshold = max(a.values(), default=0)
            for h in sorted({0,1,threshold,max(0,threshold-1),s-1,s}):
                rows = [row for b in blocks[s-h:] for row in b]
                det = detgram(phi, P, rows)
                order = min(det)
                assert order == r+sum(max(0, x-h) for x in a.values())
                assert (order == r) == (h >= threshold)
                if h == s:
                    assert det[order] == {0:(2**r)*(q*s)**(len(P)-r)}
                if h == s-1 and threshold < s:
                    leading = F((2**r)*(q*s)**(len(P)-r))
                    leading *= prod(1-F(x,s) for x in a.values())
                    assert det[order] == {0:leading}
                tests += 1
                losing += int(order > r)
    print(tests, "exact characteristic polynomials, including", losing, "with extra zeros")


def boundaries():
    phi, P, blocks, q, a, r = setup(38, 3)
    assert P == [17,23] and r == 0 and q == 1
    assert min(detgram(phi, P, blocks[0])) == 1
    assert min(detgram(phi, P, blocks[0]+blocks[1])) == 0
    phi, P, blocks, q, a, r = setup(122, 7)
    assert P == [47,53,59,67,71,73] and q == 1 and r == 0
    assert len(blocks) == 30
    assert min(detgram(phi, P, [blocks[j][0] for j in range(6)])) == 0
    assert min(detgram(phi, P, [blocks[2*j][0] for j in range(6)])) == 1
    print("N=38: insufficient rows. N=122: six consecutive rows succeed, six even frequencies fail.")


def primitive_lifts():
    tests = 0
    fibers = 0
    for n in (6,8,10,12,14,16,18,20,24,30,32,36):
        factors = prime_divisors(n)
        R = prod(factors)
        up = n*R
        G = units(n)
        phi = len(G)
        order = len(units(up))
        chars = characters(up)
        # Full conductor checked directly: the character does not descend
        # under any reduction M -> M/p.
        primitive = [c for c in chars if all(any(c[u] for u in c if u % (up//p) == 1) for p in factors)]
        expected = prod(p-1 for p in factors)
        assert len(primitive) == phi*expected
        parts = {}
        for c in primitive:
            parts.setdefault(c[1+n], []).append(c)
        assert len(parts) == expected
        base = characters(n)
        for piece in parts.values():
            assert len(piece) == phi
            t = piece[0]
            actual = {tuple((c[x]-t[x]) % order for x in G) for c in piece}
            wanted = {tuple((c[x]*order)//phi for x in G) for c in base}
            assert actual == wanted
            fibers += 1
        for sign in (-1, 1):
            rows = [c for c in primitive if c[up-1] == (0 if sign == 1 else order//2)]
            assert len(rows) == phi*expected//2
            for x in G:
                for y in G:
                    gram = collapse(Counter((c[y]-c[x]) % order for c in rows), order)
                    v = len(rows)*(x == y) + sign*(-1)**len(factors)*(phi//2)*(x+y == n)
                    assert gram == ({0:v} if v else {})
                    tests += 1
    print(fibers, "primitive fibers and", tests, "exact primitive parity Gram entries")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_restriction()
    boundaries()
    primitive_lifts()
    print("OK")
