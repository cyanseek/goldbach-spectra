"""Exact rational checks for FixedWindow.md. Python 3.10+, standard library only."""
from fractions import Fraction as Q
from math import isqrt


def require(ok):
    if not ok:
        raise ArithmeticError("invalid bound")


def exp_interval(x):
    """Positive Taylor series with a geometric bound on the omitted tail."""
    require(0 <= x <= 20)
    term = lo = Q(1)
    for k in range(1, 81):
        term *= x / k
        lo += term
    # After term 81 the ratios are at most 20/82 < 1/2.
    return lo, lo + 2 * term * x / 81


def ceil(x):
    return -(-x.numerator // x.denominator)


def weight(t):
    """Upper bound for smoothTransition(t)^2 on [0,1], rounded upwards."""
    if t in (0, 1):
        return t
    z = 1 / t - 1 / (1 - t)
    if z < -20:
        return Q(1)
    lo, hi = exp_interval(min(Q(20), abs(z)))
    b = 1 / (1 + (lo if z >= 0 else 1 / hi))**2
    return Q(ceil(b * 10**9), 10**9)


def root_floor(x):
    return Q(isqrt((10**18 * x.numerator) // x.denominator), 10**9)


def square_cost(m, theta_low):
    """Two orientations. The factor log(N)/sqrt(N) is suppressed."""
    b = cost = Q(0)
    for i in range(m):
        a = Q(3, 8) + Q(i, 16*m)
        top = max(b, weight(Q(i+1, m)))
        width = Q(1000001, 1000000) * (root_floor(1-a) + Q(1, 10**9))
        width -= theta_low * root_floor(a)
        require(width > 0)
        cost += 2 * (top-b) * width
        b = top
    require(b == 1)
    return cost


def show(name, q):
    # A printed decimal is an upper bound, never an input to a comparison.
    n = ceil(10**12 * q)
    print(f"{name} <= {n // 10**12}.{n % 10**12:012d}")


def main():
    base = 625001627654
    H = 4 * 10**18
    el, eu = Q(2718, 1000), Q(2719, 1000)
    e0, e1 = exp_interval(Q(1))
    require(el < e0 <= e1 < eu)
    require(eu**27 < base < el**28 and H < el**43)
    require(base < 2**41 and H < 2**63)
    require(3*base > 8*480000**2 and 480000 > eu**13)
    require(3*base > 8*6000**3 and 6000 > eu**8)
    require(Q(3965,1000) / 8**2 < Q(7,100))
    require(3*H > 8*1200000000**2 and 1200000000 > eu**20)
    require(3*H > 8*1000000**3 and 1000000 > eu**13)
    require(Q(721,1000)**3 < Q(3,8) and Q(855,1000)**3 > Q(5,8))
    require(10 * 200 < 13**3)
    require(20000 * 2048 < el**18 and 28800 < 12 * el**8)
    require(60 * 27**3 * 10**5 < el**27)
    require(790000**2 < base and 72000000**3 < base**2)
    require(700000000**4 < base**3 and 2700000000**5 < base**4)
    require(6000000000**6 < base**5 and 12000000000**7 < base**6)
    require(1250**6 < H and 44000**4 < H and 370000**10 < H**3)
    require(1500000**3 < H and 4300000**14 < H**5)
    sq0 = square_cost(1024, Q(995, 1000))
    sq1 = square_cost(1024, Q(15999,16000))
    cube = 2 * (Q(1000001, 1000000)*Q(855,1000) - Q(995,1000)*Q(721,1000))
    higher = 2 * Q(1001,1000) * (
        Q(1,44000) + Q(1,370000) + Q(1,1500000) + Q(63,4300000))
    full = sq1 + cube / 1250 + higher + Q(86,2*10**9) + Q(1,10**5)
    small = Q(28,790000) * (sq0 + Q(1,10**5)) + Q(2*28**2,base)
    cube0 = 2 * (Q(1000001, 1000000)*Q(855,1000) - Q(93,100)*Q(721,1000))
    small += 28 * cube0 / 72000000
    small += 56 * Q(1001,1000) * (
        Q(1,700000000) + Q(1,2700000000) + Q(1,6000000000) + Q(41,12000000000))
    show("Square coefficient at N0", sq0)
    show("Square coefficient at H", sq1)
    show("Cube coefficient at H", cube / 1250)
    show("Powers k>=4 at H", higher)
    show("Total coefficient at H", full)
    show("Absolute error at N0", small)
    require(full < Q(1,4))
    require(small < Q(1,100000))


if __name__ == "__main__":
    main()
