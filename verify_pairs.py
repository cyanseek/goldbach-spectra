"""Independent standard-library checks for PairEnergy.md. Run with python -B."""
from fractions import Fraction as Q
from itertools import combinations
from math import cos, fsum, isqrt, log, pi, prod


def collision_identity(n, sample):
    """Check the normalized products using only integers, including their N-powers."""
    assert {n - p for p in sample} == sample
    pairs = list(combinations(sorted(sample), 2))
    ordinary = prod(q-p for p, q in pairs) ** 2
    parabolic = [abs(p*(n-p)-q*(n-q)) for p, q in pairs if p+q != n]
    correction = [abs(2*p-n) for p in sample if 2*p != n]
    assert 2*len(parabolic) == 2*len(pairs)-len(correction)
    assert prod(parabolic) ** 2 * prod(correction) ** 2 == ordinary ** 2


def samples():
    nsets = 0
    for n in range(2, 23):
        representatives = range(1, n//2+1)
        for mask in range(1 << len(representatives)):
            low = {p for p in representatives if mask & (1 << (p-1))}
            collision_identity(n, low | {n-p for p in low})
            nsets += 1
    primes = {p for p in range(2, 401)
              if all(p % d for d in range(2, isqrt(p)+1))}
    for n in range(4, 401, 2):
        collision_identity(n, {p for p in primes if n-p in primes})
    print('Exact products: reflected sets', nsets, 'Goldbach samples', 199)


def power_series():
    # Rational enclosure of log(2) by 2 atanh(1/3).
    b = 40
    low = 2*sum(Q(1, (2*j+1)*3**(2*j+1)) for j in range(b))
    high = low + 2*Q(1, 3**(2*b+1))*Q(9, 8)
    assert Q(693, 1000) < low < high < Q(694, 1000)
    # Independent finite partial fraction identities and tail bounds.
    n = 600
    a = sum(Q(1, j*(j+1)**2) for j in range(1, n+1))
    z = sum(Q(1, j*j) for j in range(1, n+1))
    assert a == 2-z-Q(1, n+1)-Q(1, (n+1)**2)
    assert Q(28, 100) < 2*z-3 < 2*(z+Q(1, n))-3 < Q(30, 100)
    s = sum(Q(2, j*(2*j+3)) for j in range(1, n+1))
    assert s < Q(16, 9)-Q(4, 3)*high < Q(16, 9)-Q(4, 3)*low < s+Q(1, n)
    assert Q(-29, 100) < Q(64, 9)-Q(32, 3)*high < Q(64, 9)-Q(32, 3)*low < Q(-27, 100)
    print('Exact series intervals:', n, 'terms, log(2) from', b, 'terms')


def obstruction():
    # For N=2^320, the preceding log(2) enclosure gives log N < 223.
    n, m, L = 2**320, 12000, 223
    low = {(2*j+1)*n//(2*m)+a for j in range(m//2) for a in (0, 1)}
    sample = low | {n-p for p in low}
    assert len(sample) == 2*m and 0 < min(sample) < max(sample) < n
    assert sum(p+1 in sample for p in sample) == m
    for i, p in enumerate(sorted(sample)):
        assert abs(2*m*p-(2*(i//2)+1)*n) <= 2*m
    h = Q(1, n)
    # Regularizing lambda costs <= 2*h*(2+log N).
    bound = 2*(L+h)*(Q(1, 2*m)+h) + 2*h*(L+2)
    assert bound < Q(8, L)
    assert Q(isqrt(n), 2*m) > 10**40
    print('Exact synthetic example: N=2^320, 24000 points, Riesz average > 10^40')


def nodes():
    # Floating checks of the trigonometric formula, separate from the integer tests.
    total = 0
    for d in range(2, 65):
        values = [1+2*fsum(cos(pi*k*j/d) for k in range(1, d))
                  for j in range(2*d)]
        assert all(abs(v - (2*d-1 if j==0 else (-1)**(j+1))) < 1e-10
                   for j, v in enumerate(values))
        for i in range(d):
            for j in range(d):
                c = (values[(i-j)%(2*d)] + values[(i+j+1)%(2*d)])/(2*d)
                assert abs(c - (i==j)) < 1e-11
                total += 1
        if d >= 3:
            assert 1+fsum(1/k for k in range(1, 2*d)) < 3.5*log(d)
        else:
            assert 2**0.5 < 3.5*log(d)
    print('Floating spot checks: cardinal matrix entries', total)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    samples()
    power_series()
    obstruction()
    nodes()
    print('OK')
