"""Rational checks for DEFANT-CUBE-UNCONDITIONAL.md.

All decimals below are strings representing exact rationals. The only
transcendental function needed is exp on a bounded interval. The checks
use finite Taylor sums and an upper bound for the omitted tail.
"""

from fractions import Fraction as Q
from functools import lru_cache


checks = 0


def check(value):
    global checks
    if not value:
        raise ArithmeticError("A numerical inequality failed")
    checks += 1


@lru_cache(None)
def exp_bounds(x):
    """Return strict rational lower and upper bounds for exp(x), x != 0."""
    x = Q(x)
    if x < 0:
        lo, hi = exp_bounds(-x)
        return 1 / hi, 1 / lo
    if x == 0:
        return Q(1), Q(1)
    if x > 40:
        raise ValueError("Taylor tail outside the stated range")
    term = total = Q(1)
    for k in range(1, 129):
        term = term * x / k
        total += term
    # Successive ratios in the tail are at most x/130.
    return total, total + (term * x / 129) / (1 - x / 130)


def lower(x):
    return exp_bounds(Q(x))[0]


def upper(x):
    return exp_bounds(Q(x))[1]


def radical_factor_lt(r, target):
    # 256/(27 sqrt(r)) + 8192/(729 r^2) < target.
    t = Q(target) - Q(8192, 729 * r**2)
    return t > 0 and t**2 * r > Q(256, 27) ** 2


def epsilon_upper(v):
    v = Q(v)
    return min(Q("0.00095"), 55 * upper(-v / 2)) + Q("0.01") / v**2


def width_lower(v):
    v = Q(v)
    return (min(Q("0.00095") * lower(v), 55 * lower(v / 2))
            + Q("0.01") * lower(v) / v**2)


# Section 1. The r <= 22 bounds are from the companion bilinear proof.
for r, pi, k, count in [(23, 9, 1025, 1030),
                         (29, 10, 1818, 2120),
                         (31, 11, 3513, 4628)]:
    v = max(Q(23), r / Q("1.18"))
    check(radical_factor_lt(r, Q(k - 1, 2**pi)))
    check(Q("0.24") * lower(v / 2) / v > count)
    check(k < count)
check(lower(23) > 118 * 23)
check(radical_factor_lt(37, "1.57"))
check(lower(Q("0.232") * 3) > 2)
check(1 / lower(Q("0.232") * 37) + 4 * Q("1.57") < 7)
check(Q("0.24") * Q("1.18") > Q("0.28"))
check(1 / (2 * Q("1.18")) > Q("0.423"))
check(lower(Q("0.191") * 37) > 25 * 37)

# Section 2. Logarithms here use log(1 + x) <= x.
p0 = 3_000_000_000
s0 = 644_000_000
delta = 28_000_000
check(Q(1476, 2_000_000_000 - 1476) < Q(1600, 2_000_000_000))
check(28_314_000 - 1 > delta)
check(Q(1600, p0) < Q("0.0000006"))
check(upper("0.0000006") < Q("1.000001"))
check(p0 / Q("1.000001") > 2_900_000_000)
check(Q(1600, 2_900_000_000) < Q("0.000001"))
check(Q(p0**2, s0) > 11_000_000_000)
check(23 * delta == s0)

# Section 3. W and W/sqrt(Y) are increasing, as is W/L^3.
check(Q("0.99") * s0 > upper("20.25"))
check(epsilon_upper("20.25") < Q("0.001"))
check(Q("1.001") * upper(35) < 10**19)
check(Q("1.95")**2 * Q("1.001") < 4)
check(Q("0.00006") * Q("2.001") / Q("0.01") < Q("0.013"))
check(upper(23) / delta < 2000 < width_lower("20.25") / 40)
check(2000 + 20 + 24 * (2 * 120 + 2) == 7828)
for a, b, w, left, right in [
    ("20.25", 21, 600_000, "21.97", "21.28"),
    ("21", 22, 1_200_000, "22.60", "22.15"),
    ("22", 23, 3_200_000, "23.12", "23.06")
]:
    check(width_lower(a) > w)
    rel = min(Q("0.00095") * lower(Q(a) / 2), Q(55))
    check(24 * (1 - 2 / rel) > Q(left))
    check((b + Q("0.001")) * (1 + Q(7828, w)) < Q(right))
    check(Q(left) > Q(right))
check(Q("0.00095") * lower(Q(23, 2)) > 55)
check(Q("1.07") * (1 - Q(2, 55)) / (1 + Q("0.001") / 23) > Q("1.030"))
for a, b, n, w in [(23, 25, 140, 5_500_000), (25, 30, 350, 15_000_000)]:
    check(width_lower(a) > w)
    check(Q("1.07") * b * (2 * n + 3) < Q("0.003") * w)
check(Q("1.07") * (2 * Q("1.15") + Q(5, 30**2)) < Q("2.5"))
check(Q("2.5") * 30**3 / (55 * lower(15)) < Q("0.001"))
check(width_lower("20.25") / Q("20.25")**3 > 12)
check(Q("1.15") + Q(1, 30**2) < Q("1.16"))
check((5 - 3 * Q("1.16")) * 20**2 > 3)

# Sections 4 and 5. Mesh growth and total swap costs.
for a, b, h0, amax, n, growth, hmax, cost in [
    ("20.25", 23, "20", "24", 120, 2300, 2000, "0.117"),
    ("23", 25, "24.61", "26.75", 140, 3700, 2600, "0.082"),
    ("25", 30, "26.75", "32.1", 350, 900000, 382000, "0.082")
]:
    check(Q(h0) * (lower(n / (Q("1.001") * Q(amax) + 1)) - 1) > growth)
    check(max(2000, upper(b) / delta) <= hmax < growth)
    check(n * epsilon_upper(a) < Q(cost))
check(Q("1.001") * Q("1.07") + Q(1, 30) < Q("1.15"))
check(Q("1.16") * (55 * 30**2 * upper(-15) + Q("0.01")) < Q("0.082"))
check(Q("1.000001") * upper("0.117") * Q("0.88") < 1)
check(Q("0.88") * p0 > 2_000_000_000)
check(1600 / Q("0.88") < 2000)
check(4000 * 36**2 < delta)
check(Q("0.88") * lower(Q("0.13") - Q("0.001") / 40) > 1)
check(Q("0.99") * 36 > 35)
check(2 * Q("0.00006") / Q("0.99")**2 < Q("0.000124") < Q(1, 8000))
check(1 / (1 - Q("0.000001") / Q("0.99")) < Q("1.001"))
for cost, gain, rmin, h in [("0.117", "0.881", "23", "20"),
                             ("0.082", "0.916", "1.18", "1.07")]:
    check(1 / Q("1.001") - Q("1.001") * Q(cost) > Q(gain))
    check(Q(gain) * Q(rmin) > Q(h))

print(f"{checks} exact numerical inequalities passed")
