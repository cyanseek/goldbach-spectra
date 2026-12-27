"""Exact local example for the record histogram and Gram theorems.

Requires python-flint==0.9.0. Primality is checked with fmpz.is_prime.
Only quotients by the common primorial and its totient are constructed.
The reduction of all competitors to the support budget is a theorem input.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

from flint import fmpz

Y = (1 << 264) + 397327
B = 1024
P, E, K = 7, 4, 24
LOW = (-66, -6, 0)
HIGH = (38, 60, 86)


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def subsets(values):
    for r in range(len(values) + 1):
        yield from combinations(values, r)


def ratio(lo, hi, shift):
    return Fraction(prod(Y + t - shift for t in hi),
                    prod(Y + t - shift for t in lo))


def signature(lo, hi):
    return tuple(sum((Y + t) % P == b for t in hi)
                 - sum((Y + t) % P == b for t in lo)
                 for b in range(P))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def profile(lo, hi):
    return ratio(lo, hi, 0), ratio(lo, hi, 1), signature(lo, hi)


def main():
    check(K >= 1 and B >= 4 and 4 * B**(K+1) < Y - 1, "size")
    check(fmpz(P).is_prime() and E <= P-1 and E*(P-1) <= K
          and 2*B+1 < P**E, "modulus")
    lo = [t for t in range(-B, 1) if fmpz(Y+t).is_prime()]
    hi = [t for t in range(1, B+1) if fmpz(Y+t).is_prime()]
    m = len(LOW)
    check(len(set(LOW)) == len(set(HIGH)) == len(HIGH) == m
          and set(LOW) <= set(lo) and set(HIGH) <= set(hi), "pairs")
    check(4 * (sum(HIGH)-sum(LOW)) <= B, "cost")
    columns = [signature((x,), (y,)) for x, y in zip(LOW, HIGH)]
    gram = [[dot(u, v) for v in columns] for u in columns]
    d = min(gram[i][i] for i in range(m))
    energy = sum(z*z for row in gram for z in row)
    b = c = 1
    check(b * energy < ((c+1)*d)**2, "Gram test")

    eligible = []
    for a, z in product(subsets(lo), subsets(hi)):
        if len(a) == len(z) and sum(z)-sum(a) <= B:
            eligible.append(profile(a, z))
    selected = set()
    images = set()
    for ids in subsets(range(m)):
        x, phi, vector = profile([LOW[i] for i in ids], [HIGH[i] for i in ids])
        selected.add(vector)
        u, phi_u, histogram = max(t for t in eligible if t[1] <= phi)
        check(x <= u < 2 and u*Y <= Y+4*B and vector == histogram, "lift")
        check(all(v <= u or psi > phi_u for v, psi, _ in eligible), "strict")
        images.add(u)
    check(len(images) >= len(selected) >= comb(m-c, b), "lower bound")
    print(f"Y={Y} B={B} k={K} p={P} e={E}")
    print(f"offsets={lo + hi}")
    print(f"Gram={gram} d={d} energy={energy}")
    print(f"profiles={len(eligible)} Gram_lower_bound={comb(m-c,b)} "
          f"signatures={len(selected)} distinct_record_ratios={len(images)}")


if __name__ == "__main__":
    main()
