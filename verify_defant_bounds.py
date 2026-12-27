"""Exact arithmetic checks for the numerical margins in the two cube papers.

This script checks inequalities between the stated bounds. The analytic estimates
are proved separately. The finite integer witnesses are checked by check_defant_cube.cpp.
"""
from fractions import Fraction as R
from math import factorial

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

P = 3_000_000_000


def exp_bounds(x: int, n: int = 100):
    """Rational lower and upper bounds by a Taylor sum and a geometric tail."""
    partial = sum(R(x**j, factorial(j)) for j in range(n))
    ratio = R(x, n + 1)
    assert 0 < ratio < 1
    return partial, partial + R(x**n, factorial(n)) / (1-ratio)


# Numerical endpoint and elementary derivatives used for monotonicity.
assert exp_bounds(21)[1] < P < exp_bounds(22)[0]
assert exp_bounds(7)[0] > 4**5  # log 4 < 7/5
assert 54000**2 < P and 37**6 < P
assert R(22, 37) < R(3, 5)
assert R(4, 3)*(R(7, 5)+R(3, 5)) < 3


def dusart(y, c):
    """Check (1+y)/(L-1+y)-1/(L-1.1)>c/L for every L>=21."""
    a, b = 1-y, R(11, 10)
    # L((1+y)(L-b)-(L-a))-c(L-a)(L-b), with L=u+21
    A, B, C = y-c, a-(1+y)*b+c*(a+b), -c*a*b
    assert A > 0 and 42*A+B > 0 and 441*A+21*B+C > 0


dusart(R(1, 100), R(0))
dusart(R(1, 4), R(6, 25))
dusart(R(1, 3), R(31, 100))
assert P > 22*100*10000
assert R(3, 2)-R(100, 99) > R(12, 25)
assert R(3, 4)**5 > R(12, 25)**2
assert R(6, 25)*R(12, 25)*R(3, 10) == R("0.03456")
assert R("0.03456")*R(54000, 22**2) > R("3.8")
assert R(8, 3)/R(6, 25) < 12
# pi > 31/10 is enough for the coefficient 11.
assert 8/R(31, 10)/R(6, 25) < 11
assert 11*(R(5, 2)*22+17) < 54000
assert 2*(R(5, 2)*22+16) < R(3, 4)*P
assert R("1.01")*R(5, 2) < R("3.3")
assert R("1.01")*(R(5, 2)*21+13)+1 < R("3.3")*21
print("RH argument: log endpoint and analytic margins passed.")

assert (R(99, 100)-R(1, 16))/R(5, 4)**4 > R(3, 8)
assert (1-R(32, 100)**2/6)**2 > R(19, 20)
assert R(22, 7)*R(101, 1000) < R(32, 100)
assert R(20, 19)*(1+R(22, 35)) < R(33, 25)**2
assert R(33, 25)+R(1, 54000) < R(4, 3)
assert 8*R(16, 9)**2 < 26
bounds = {2:22, 3:29, 5:40, 7:63, 11:98, 13:176, 17:303, 19:567}
for j, (r, b) in enumerate(bounds.items(), 1):
    y = R(b-1, 2**j) - R(8192, 729*r*r)
    assert y > 0 and y*y*r > R(256, 27)**2
assert R(6, 25)**2*P > (590*22)**2
assert exp_bounds(11)[1] < 60184
print("Bilinear argument: constants for all orders through 22 passed.")

assert R(54000, 22**2) > 100
assert R(8)*(R(5, 2)*21+17) < 24*3*21**2
assert R(9,80)*(R(9,125)*48-R(33,10)) > R(1,60)
assert R(9,80)*(R("0.03456")-R(33,10)*R(22**2,54000)) > R(1,2000)
print("Short-window lower bounds passed.")
