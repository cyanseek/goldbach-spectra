"""Exact tests of reflected finite-field interpolation and prime-power lifts.

Python 3.10+, standard library. All bounds below use integers or Fractions.
"""
from collections import Counter
from fractions import Fraction
from math import isqrt


def sieve(n):
    p = bytearray(b'\x01')*(n+1)
    p[0] = p[1] = 0
    for k in range(2, isqrt(n)+1):
        if p[k]:
            p[k*k:n+1:k] = bytes((n-k*k)//k+1)
    return p


def matrix_rank(q, sample, d):
    rows = [[pow(x, j, q) for j in range(d)] for x in sample]
    r = 0
    for j in range(d):
        k = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if k is None:
            continue
        rows[k], rows[r] = rows[r], rows[k]
        v = pow(rows[r][j], -1, q)
        for i in range(r+1, len(rows)):
            u = rows[i][j]*v
            rows[i] = [(y-u*x) % q for x, y in zip(rows[r], rows[i])]
        r += 1
    return r


def finite_pairs(stop=2000):
    prime = sieve(stop)
    primes = [q for q in range(3, isqrt(stop)+1) if prime[q]]
    total = windows = matrices = lifts = maxlevel = 0
    zero_exception = critical_exception = None
    for n in range(10, stop+1, 2):
        sample = [x for x in range(1, n) if prime[x] and prime[n-x]]
        m = len(sample)
        large_sum = Fraction(0)
        for q in primes:
            if q*q > n:
                break
            raw = Counter(x % q for x in sample)
            scatter = sum((q*raw[a]-m)**2 for a in range(q))
            large_sum += Fraction(scatter, q)
            if n > q**4:
                continue
            total += 1
            A = set(range(q)) - {0, n % q}
            full = [a*(n-a) % q for a in range(q)]
            D = Counter(full[a] for a in A)
            C = Counter(x*(n-x) % q for x in sample)
            B, V = set(D), set(C)
            center = n//2 % q
            assert len(A) == q-2+(n % q == 0)
            assert len(B) == (q-1)//2
            assert V-B == ({0} if prime[n-q] else set())
            assert (len(V) >= len(B)) == (len(B-V) <= prime[n-q])
            if not zero_exception and n >= 100 and len(B-V) == 1 and 0 in V:
                zero_exception = (n, q, m, min(B-V), len(B))
            if q <= 17:
                assert matrix_rank(q, sorted(V), len(B)) == min(len(B), len(V))
                matrices += 1
            missing = A-set(raw)
            assert m*m*len(missing) <= scatter
            assert len(B-V) <= len(missing)
            den = len(A)
            cubic = sum(abs(den*C[b]-m*D[b])**3 for b in B)
            assert cubic == sum(D[full[a]]**2*abs(den*raw[a]-m)**3 for a in A)
            for a in A:
                b = full[a]
                assert C[b] == D[b]*raw[a] and D[b] == 2-(a == center)
            if cubic < m**3:
                assert B <= V
            if n % q:
                assert D[full[center]] == 1
                packet = sum(1 for x in sample if (2*x-n) % q == 0)
                assert packet == C[full[center]] == raw[center]
                assert abs((q-2)*packet-m)**3 <= cubic
            for h in range(q):
                T = sum(c for b, c in C.items() if ((b+h) % q)**2 <= q)
                K = sum(1 for b in full if ((b+h) % q)**2 <= q)
                assert (q*T-m*K)**2 <= K*scatter
                windows += 1
            k, w = 2, q*q
            while w <= n:
                actual = {x % w for x in sample}
                image = {x*(n-x) % w for x in sample}
                maxlevel = max(k, maxlevel)
                for a in range(w):
                    if a % q not in A:
                        continue
                    hit = a*(n-a) % w in image
                    if (2*a-n) % q:
                        assert hit == (a in actual)
                        lifts += 1
                    elif not critical_exception and hit and a not in actual and q >= 5 and k == 2 and q**3 <= n:
                        critical_exception = (n, q, k, a, a*(n-a) % w)
                k, w = k+1, w*q
        assert large_sum <= 8*n*m
    assert zero_exception and critical_exception
    print('targets', (stop-8)//2, 'target-primes', total, 'shifts', windows,
          'matrices', matrices)
    print('regular rows', lifts, 'maximum level', maxlevel)
    print('rank with a hole (N,q,M,missing,rank)', zero_exception)
    print('critical failure of reverse implication (N,q,k,a,U)', critical_exception)


def deletion(n=2**20, Q=256):
    prime = sieve(n)
    sample = {x for x in range(1, n) if prime[x] and prime[n-x]}
    tests = [q for q in range(Q, 2*Q) if prime[q] and n % q][:isqrt(Q)]
    assert len(tests) == isqrt(Q) and all(q*q <= n <= q**4 for q in tests)
    retained = sample.copy()
    chosen = []
    for q in tests:
        H = isqrt(q)+1
        center = n//2 % q
        excluded = {0, n % q, center}
        regular = min(set(range(q))-excluded)
        excluded.update({regular, (n-regular) % q})
        retained = {x for x in retained if x % q not in excluded}
        freq = Counter(x*(n-x) % q for x in retained)
        start = min(range(q), key=lambda i: sum(freq[(i+j) % q] for j in range(H)))
        retained = {x for x in retained if (x*(n-x)-start) % q >= H}
        chosen.append((q, start, regular))
    assert {n-x for x in retained} == retained and retained
    for q, start, a in chosen:
        V = {x*(n-x) % q for x in retained}
        assert len(V) < (q-1)//2 and 0 not in V
        assert all((b-start) % q > isqrt(q) for b in V)
        assert all((2*x-n) % q for x in retained)
        assert all((x*(n-x)-a*(n-a)) % (q*q) for x in retained)
    print('deterministic deletion (N,M,kept,empty windows)', n, len(sample),
          len(retained), len(tests))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    finite_pairs()
    deletion()
    deletion(Q=40)
    print('OK')
