"""Integer and rational checks for PacketModel.md, Python 3.10 or later.

No downloaded tables, randomness or third-party packages.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb, isqrt


def sieve(n):
    p = bytearray(b'\x01')*(n+1)
    p[0] = p[1] = 0
    for k in range(2, isqrt(n)+1):
        if p[k]:
            p[k*k:n+1:k] = bytes((n-k*k)//k+1)
    return p


def finite(stop=2000):
    prime = sieve(stop)
    factors = [[] for _ in range(stop+1)]
    for p in range(2, stop+1):
        if not prime[p]:
            continue
        d = p
        while d <= stop:
            for v in range(d, stop+1, d):
                factors[v].append(p)
            d *= p
    rough = geometric = total = 0
    hist = Counter()
    for n in range(10, stop+1, 2):
        S = {x for x in range(2, n) if prime[x] and prime[n-x]}
        signs = []
        one = two = ordered = squares = 0
        for p in range(2, n-1):
            if not prime[p]:
                continue
            m = n-p
            ok = all(q**3 > n for q in factors[m])
            uv = [(u, m//u) for u in range(2, isqrt(m)+1)
                  if u**3 > n and prime[u] and m % u == 0 and prime[m//u]]
            if not ok:
                assert not uv
                continue
            assert len(factors[m]) in (1, 2)
            assert len(uv) == int(not prime[m])
            signs.append((-1)**len(factors[m]))
            one += int(prime[m])
            two += len(uv)
            for u, v in uv:
                ordered += 2-(u == v)
                squares += (u == v)
        assert sum(signs) == two-one and one <= len(S)
        assert ordered+squares == 2*two
        rough += len(signs)
        k = n//2
        A = {n-2*x for x in S if 2*x < n}
        for r in (3, 5, 7, 11):
            triples = set()
            count = 0
            for a in range(1, (k-1)//(r*r)+1):
                if all(prime[k-z] and prime[k+z] for z in (a, r*a, r*r*a)):
                    count += 1
                    x, y, z = 2*a, 2*r*a, 2*r*r*a
                    assert x in A and y in A and z in A
                    assert x < y < z and x*z == y*y
                    triples.add((x, y, z))
            assert len(triples) == count
            geometric += count
        for x in S:
            d = abs(2*x-n)
            if not d:
                continue
            j = sum(q*q <= n <= q**4 for q in set(factors[d]))
            assert j <= 3
            assert sum((-1)**b * comb(j, b) for b in range(5)) == int(j == 0)
            total += 1
            hist[j] += 1
    print('rough entries', rough, 'geometric triples', geometric,
          'noncentral gaps', total, 'histogram', sorted(hist.items()))


def finite_model():
    # Check the affine local densities for six forms and for the semiprime sieve.
    rows = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        for k in range(p):
            for r in (7, 11, 13, 31):
                if p == r and k == 0:
                    continue
                out = {a for a in range(p)
                       if any((k+c*a) % p == 0 for c in (1, -1, r, -r, r*r, -r*r))}
                assert len(out) <= 6 and len(out) < p
                rows += 1
            for u in range(1, p):
                good = sum(1 for v in range(1, p) if (k-u*v) % p)
                assert F(p*good, (p-1)**2) == F(p*(p-2+(k == 0)), (p-1)**2)
    # The simplex has volume 1/6 and exp(7/10) > 2 by its first five terms.
    x = F(7, 10)
    assert 1+x+x*x/2+x**3/6+x**4/24 > 2
    assert 1-x+x*x/2-F(1, 36) > F(517, 1000)
    print('admissible six-form local rows', rows)


def polynomial_phases():
    # Nonzero shifts in the square of a complete quadratic sum vanish
    # by exact equidistribution of the phase differences, all a and h.
    rows = 0
    for q in (3, 5, 7, 11, 13, 17, 19):
        residues = set(range(q))
        for N in range(q):
            for step in range(1, q):
                xs = [(step*x+N+1) % q for x in range(q)]
                values = [x*(N-x) % q for x in xs]
                for h in range(1, q):
                    diff = [(values[(x+h) % q]-values[x]) % q for x in range(q)]
                    for a in range(1, q):
                        assert {a*v % q for v in diff} == residues
                        rows += 1
    print('complete quadratic nonzero shifts', rows)


def reflected(n=2**20):
    prime = sieve(n)
    Q = [q for q in range(3, isqrt(n)+1, 2) if prime[q] and n <= q**4]
    assert all(n % q for q in Q)
    S = {x for x in range(3, n, 2) if prime[x] and prime[n-x]}
    idx = set(Q)
    initial = {x for x in S if x not in idx and n-x not in idx
               and all((2*x-n) % q for q in Q)}
    T = initial.copy()
    witnesses = []
    for q in Q:
        if q**3 > n:
            continue
        freq = Counter(x % (q*q) for x in T)
        a = min((i for i in range(q*q) if i % q not in {0, n % q}
                 and (2*i-n) % q), key=lambda i: freq[i])
        T = {x for x in T if (x-a) % (q*q) and (n-x-a) % (q*q)}
        assert all((x*(n-x)-a*(n-a)) % (q*q) for x in T)
        witnesses.append((q,a))
    assert {n-x for x in T} == T and len(T)*2 > len(S)
    for q in Q:
        values = {x*(n-x) % q for x in T}
        assert 0 not in values and len(values) < (q-1)//2
        assert all((2*x-n) % q for x in T)
    a = b = discrepancy = 0
    for x in sorted(S):
        a += 1
        b += int(x in T)
        discrepancy = max(discrepancy, abs(a*len(T)-b*len(S)))
    print('reflected sample (N,full,initial,kept,prime tests,lift tests)',
          n, len(S), len(initial), len(T), len(Q), len(witnesses))
    print('maximum left-ray discrepancy', F(discrepancy, len(S)*len(T)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    finite()
    finite_model()
    polynomial_phases()
    reflected()
    print('OK')
