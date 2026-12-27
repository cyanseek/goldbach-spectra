"""Exact finite checks accompanying GapRigidity.md. Python >= 3.10, stdlib only."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import combinations
from math import factorial, isqrt, prod


def primes_through(bound):
    sieve = bytearray(b"\x01") * (bound + 1)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes(1 + (bound - p * p) // p)
    return [p for p in range(2, bound + 1) if sieve[p]]


def pair(added, removed, order):
    return tuple(
        Fraction(prod(p - d for p in added), prod(p - d for p in removed))
        for d in (0, order)
    )


def test_bound(d, y, h):
    return d > 0 and y > 2 and all(
        d ** (i + 1) < (1 << (i - 1)) * factorial(i - 1) * (i + 1) * (y - d)
        for i in range(1, h + h % 2)
    )


def check_records(limit=1600):
    """Search all admissible supports directly from the shifted product cap."""
    primes = primes_through(2 * limit + 100)
    totals = [0] * 4
    alternatives = blocks = 0
    for order in (1, 2, 3, 7, 19, 47, 97):
        eligible = primes[bisect_right(primes, order) :]
        for k in range(1, bisect_right(eligible, limit)):
            w = eligible[k]
            y = w - order
            start = bisect_left(eligible, w - isqrt(2 * y))
            cases = []
            for h in range(1, 5):
                last = eligible[k : k + h]
                # The top prime is retained. Terminal omissions reduce to a lower h.
                for holes in combinations(eligible[start : k + h - 1], h):
                    d = sum(last) - sum(holes)
                    if test_bound(d, y, h):
                        totals[h - 1] += 1
                        cases.append(pair(last, holes, order))
            if not cases:
                continue
            blocks += 1
            bound = max(shifted for _, shifted in cases)
            # Any support of rank below k has density >= that of the first k-1.
            # Higher ranks have shifted ratio >= y. Repetition at rank k costs >= 2.
            assert bound < min(2, y)
            assert all(shifted * (eligible[k - 1] - order) < value * eligible[k - 1]
                       for value, shifted in cases)

            # If shifted ratio <= bound, every individual exchanged pair obeys it
            # as well. Enumerate all such sets with no parity or moment restrictions.
            min_missing = order + (y * bound.denominator + bound.numerator - 1) // bound.numerator
            max_added = order + ((eligible[k - 1] - order) * bound.numerator // bound.denominator)
            assert max_added < 2 * limit + 100
            missing = eligible[bisect_left(eligible, min_missing) : k]
            extra = eligible[k : bisect_right(eligible, max_added)]
            options = [(Fraction(1), Fraction(1))]
            for size in range(1, min(len(missing), len(extra)) + 1):
                if pair(extra[:size], missing[-size:], order)[1] > bound:
                    break
                for e in combinations(extra, size):
                    for p in combinations(missing, size):
                        value, shifted = pair(e, p, order)
                        if shifted <= bound:
                            options.append((shifted, value))
            alternatives += len(options)
            options.sort()
            j = 0
            best = Fraction(0)
            for value, shifted in sorted(cases, key=lambda c: c[1]):
                while j < len(options) and options[j][0] <= shifted:
                    best = max(best, options[j][1])
                    j += 1
                assert best == value, (order, w, value, shifted, best)
    assert min(totals) > 0
    print("records by h", totals, "rank blocks", blocks, "supports", alternatives)


def symmetric(values):
    coeffs = [1]
    for x in values:
        coeffs.append(0)
        for i in range(len(coeffs) - 1, 0, -1):
            coeffs[i] += x * coeffs[i - 1]
    return coeffs


def check_signs():
    """Exhaust the Descartes sign claim on bounded integer data."""
    counts = [0, 0, 0]
    matched = strict = 0
    for m in (2, 4, 6):
        for size in range(m, 8):
            patterns = {}
            for b in combinations(range(11), size):
                key = tuple(symmetric(b)[1:m])
                patterns.setdefault(key, []).append(b)
            for a in combinations(range(-8, 11), size):
                if sum(t >= 0 for t in a) > m:
                    continue
                coeffs = symmetric(a)
                if min(coeffs[:m]) < 0:
                    continue
                counts[m // 2 - 1] += 1
                seen_positive = False
                for i in range(m, size + 1):
                    c = (-1) ** i * coeffs[i]
                    assert c >= 0 or not seen_positive
                    seen_positive |= c > 0
                for b in patterns.get(tuple(coeffs[1:m]), ()):
                    if a == b:
                        continue
                    matched += 1
                    compares = [
                        prod(t - x for x in a) > prod(t - x for x in b)
                        for t in (23, 17, 13, 11)
                    ]
                    strict += any(compares)
                    assert compares == sorted(compares)
    print("sign lists by m", counts, "matched pairs", matched, "strict", strict)


def check_counterexample():
    def prime(n):
        return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))

    a = [826849, 826729, 826151]
    b = [826957, 826561, 826211]
    assert len(set(a + b)) == 6 and all(prime(p) for p in a + b)
    v = max(a + b)
    top = [p for p in range(v, 826926, -1) if prime(p)]
    assert top == [826957, 826939, 826927]
    w = top[-1]
    d = sum(top) - sum(a)
    assert sum(a) == sum(b)
    assert prod(a) - prod(b) == 24
    assert prod(p - 1 for p in a) == prod(p - 1 for p in b)
    assert test_bound(d, w - 1, 2) and not test_bound(d, w - 1, 3)
    print("counterexample", "D", d, "D^2", d * d, "2t", 2 * (w - 1 - d))


if __name__ == "__main__":
    check_counterexample()
    check_signs()
    check_records()
