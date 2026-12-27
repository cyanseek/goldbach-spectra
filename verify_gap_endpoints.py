"""Finite reduction for Questions 6 and 7. Published gap caps are inputs."""

from collections import deque
from itertools import combinations
from math import isqrt, prod

LIMIT = 52_000_000
# For each endpoint: a conservative gap cap and prime witnesses around it.
# The prime witnesses are verified below, independently of the gap tables.
RANGES = {
    4 * 10**18: (1476, [
        (-117, 2, (2, 3, 19, 157, 547, 25657, 15924371)),
        (273, 5, (2, 2, 2, 2, 3, 2459, 2633, 10007, 1286191)),
        (351, 6, (2, 3, 5, 5, 1129, 7561, 3123888701)),
        (567, 5, (2, 3, 19, 1117, 20753, 1513634719)),
        (979, 2, (2, 59, 257, 4271, 14699, 2101007)),
        (1017, 5, (2, 2, 2, 3, 43, 67, 60091, 962711279)),
        (1131, 15, (2, 3, 3, 3, 3, 5, 7, 17, 823, 89413, 563933)),
    ]),
    10**20: (1854, [
        (-59, 2, (2, 2, 5, 67, 113, 6779, 9907, 9833519)),
        (757, 2, (2, 2, 23, 337, 10271, 32173, 9760633)),
        (801, 11, (2, 2, 2, 2, 2, 3, 3, 5, 5, 97, 26209, 32779, 166667)),
        (993, 5, (2, 2, 2, 2, 2, 3, 7, 13, 479, 577, 11731, 3530539)),
        (1243, 2, (2, 11, 73, 79, 199, 1559, 2540552513)),
        (1323, 3, (2, 3, 3, 17, 59, 227, 2731, 60637, 147347)),
        (1663, 5, (2, 17, 1289, 2179, 4513, 232030781)),
    ]),
}


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def endpoint_checks():
    for endpoint, (bound, certs) in RANGES.items():
        offsets = [d for d, _, _ in certs]
        assert len(offsets) == 7 and offsets == sorted(set(offsets))
        assert offsets[0] < 0 < offsets[1] and offsets[-1] - offsets[0] < bound
        for d, base, factors in certs:
            p = endpoint + d
            assert prod(factors) == p - 1 and all(prime(f) for f in factors)
            assert pow(base, p - 1, p) == 1
            assert all(pow(base, (p - 1) // f, p) != 1 for f in set(factors))
        assert 6 * 5 * bound**2 < 2 * (LIMIT - 1)
        assert 2 * bound**2 * 61 < 60 * LIMIT
        print("endpoint", endpoint, "input cap", bound, "prime offsets", offsets)


def stream_primes(end, span=1 << 18):
    basis = [p for p in range(2, isqrt(end) + 1) if prime(p)]
    for low in range(2, end + 1, span):
        high = min(low + span, end + 1)
        flags = bytearray([1]) * (high - low)
        for p in basis:
            if p * p >= high:
                break
            a = max(p * p, (low + p - 1) // p * p)
            if a < high:
                flags[a - low :: p] = bytes(1 + (high - 1 - a) // p)
        for i, ok in enumerate(flags):
            if ok:
                yield low + i


def exact_windows(p, x, y, z):
    # E(2) is open on the left and closed on the right.
    lo, hi = x*y//p, 1 + (x-1)*(y-1)//(p-1)
    assert not any(prime(t) for t in range(lo + 1, hi + 1))
    # A forbidden pair p < q < t requires (p-1)(q-1)^2 < R.
    R = (x-1)*(y-1)*(z-1)
    for q in range(p + 1, 2 + isqrt((R - 1) // (p - 1))):
        if prime(q):
            lo, hi = max(q, x*y*z//(p*q)), 1 + R//((p-1)*(q-1))
            assert not any(prime(t) for t in range(lo + 1, hi + 1)), (p, q)


def find_competitor(seq):
    """Return an actual witness or certify that none exists."""
    p, l, v = seq[0], seq[-2], seq[-1]
    upper = 1 + (l - 1) * (v - 1) // (p - 1)
    missing = seq[1:-1]
    added = [e for e in range(v, upper + 1, 2) if prime(e)]
    assert (v - 1) // (p - 1) < p
    for d in range(1, 1 + (v - 1) // (p - 1)):
        for j in range(1 + min(len(missing), len(added))):
            if j and d * (p - 1) * prod(e - 1 for e in added[:j]) > (
                    (v - 1) * prod(t - 1 for t in missing[-j:])):
                break
            for m in combinations(missing, j):
                z1, z2 = v * prod(m), (v - 1) * prod(t - 1 for t in m)
                for e in combinations(added, j):
                    if d * p * prod(e) <= z1:
                        continue
                    if d * (p - 1) * prod(t - 1 for t in e) <= z2:
                        return p, v, d, m, e
    # Lower rank is impossible by density. Higher rank is impossible for p > 2.
    assert (l - 1) * (v - p) < v * (p - 1), seq
    return None


def all_indices():
    # The two fixed starts are independent of the large gap tables.
    primes = [p for p in range(2, 273) if prime(p)]
    chain = [q for q in primes if 127 <= q <= 251]
    assert chain[0] == 127 and chain[-1] == 251
    for p, repeated in ((11, 31), (13, 37)):
        seq = primes[primes.index(p):]
        for v in seq[1:]:
            if v < 29:
                assert find_competitor(seq[:seq.index(v) + 1]) is None
        assert seq[4 if p == 11 else 3] == 23
        assert prime(repeated) and 3*p > repeated and repeated-1 == 3*(p-1)
        # A squarefree witness also exists for each v>=29. Check the initial
        # range directly, then validate the covering inequalities for all v>=273.
        vertices = [v for v in primes if 29 <= v < 273]
        for v in vertices:
            assert any(prime(t)
                       for q in primes if p < q < v
                       for t in range(q*v//p + 1, 2 + (q-1)*(v-1)//(p-1)))
        for q, z in zip(chain, chain[1:] + [2*chain[0]]):
            slope = p*(q-1) - (p-1)*z
            assert slope > 0 and 273*slope >= p*(q-p)
        print("all indices", p, "initial vertices", len(vertices), "cover length", len(chain))


def small_starts():
    q = deque(maxlen=7)
    witnesses = {j: [] for j in range(2, 7)}
    searches = {j: 0 for j in range(2, 7)}
    maximum = []
    wraps = []
    direct = []
    tested = 0
    for prime_start in stream_primes(LIMIT + 1000):
        q.append(prime_start)
        if len(q) < 7:
            continue
        p, x, y, z, u, l, v = q
        if p > LIMIT:
            break
        tested += 1
        a, b = x-p, y-p
        if a*b >= p:
            wraps.append(p)
        rem = (a*b) % p
        assert rem * 61 <= 60*p
        if rem * 61 == 60*p:
            maximum.append(p)
        if p >= 11 and (z-p)**2 >= 2*(p-1):
            direct.append(p)
            exact_windows(p, x, y, z)
        if p >= 11 and (v - p) * (l - p) >= 2 * (p - 1):
            seq = list(q)
            for j in range(2, 7):
                if (seq[j] - p) * (seq[j-1] - p) < 2 * (p - 1):
                    continue
                searches[j] += 1
                witness = find_competitor(seq[:j+1])
                if witness is not None:
                    witnesses[j].append(witness)
    else:
        raise AssertionError("Extend the sieve beyond the final start")
    assert maximum == [61] and not witnesses[2] and not witnesses[3]
    print("prime starts", tested, "attaining 60/61", maximum)
    print("product at least p", wraps)
    print("direct E(2), E(3) tests", len(direct), direct)
    print("searches by j", searches)
    for j in witnesses:
        print("failures", j, [row[0] for row in witnesses[j]])
        for row in witnesses[j]:
            print("witness (p, v, d, omitted, added)", row)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O")
    all_indices()
    endpoint_checks()
    small_starts()
