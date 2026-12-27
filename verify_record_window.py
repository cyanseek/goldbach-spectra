"""An exact multi-exchange instance of RecordWindow.equal_count_record.

Requires python-flint==0.9.0. Work with the ratio n/P(Y), cancelling all
common factors of the primorial. The theorem proves the record property.
The enumeration itself just verifies the theorem inputs and counts them.
"""
from fractions import Fraction
from itertools import combinations
from math import prod
from flint import fmpz


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def main():
    y = 2**388 + 1184845
    h = 7
    b = h*h
    check(4*(4*b)**(7*h+1)+1 < y, "size")
    left = [i for i in range(-b, 1) if fmpz(y+i).is_prime()]
    right = [i for i in range(1, b+1) if fmpz(y+i).is_prime()]
    print(f"Y={y} h={h} left={left} right={right}")
    vectors = {}
    for s in range(min(len(left), len(right))+1):
        for lo in combinations(left, s):
            for hi in combinations(right, s):
                v = Fraction(prod(y+x for x in hi), prod(y+x for x in lo))
                if y*v > y+b:
                    continue
                check(v >= 1 and sum(hi)-sum(lo) <= b, "budget")
                check(v not in vectors, "duplicate support")
                vectors[v] = (lo, hi)
    check(((-18, 0), (2, 26)) in vectors.values(), "missing two-pair example")
    for q in sorted(vectors):
        lo, hi = vectors[q]
        print(f"removed={lo} inserted={hi} cost={sum(hi)-sum(lo)}")
    print(f"equal_count_candidates={len(vectors)}")


if __name__ == "__main__":
    main()
