"""Exact finite checks for VCExchange.md, Python 3.10+, standard library only.

These checks do not evaluate large Weyl sums or test any asymptotic statement.
All exponent arithmetic uses fractions, including the strict margin in Lemma 5.5.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, gcd, isqrt, prod


def power_checks():
    alpha, width = F('0.249'), F('0.276')
    short = F('0.217')
    tau, tail, split = F('3.880'), F('3.881'), F('3.300')
    delta, small = F('0.1244'), F('0.0001')
    loss, harmonic = width-alpha, F('0.02705')
    eps0 = F('0.0001')
    D = min(2**(4-1), 2*4*(4-1))
    assert D == 8 and width+alpha == F('0.525') and alpha < F(1,4)
    strict = {}

    def margin(label, left, right):
        assert left < right, (label, left, right)
        strict[label] = right-left

    margin('Schwartz tail', tau, tail)
    margin('exceptional labels', 2*delta+small, alpha)
    margin('Fejer lower bound', loss, harmonic)
    margin('Fejer good phases', harmonic, delta)
    margin('Baker threshold', harmonic, short*(F(1,D)-eps0))
    margin('common rational', 9*harmonic, 3*short)
    margin('rational error', 4*harmonic-3*short, -4*loss)
    margin('fourth coefficient', tail-4, -4*loss)
    margin('third coefficient at fourth-order cancellation', tau-4, -4*loss)
    margin('split above cancellation', tau-1, split)
    margin('shorter block', short, width)
    margin('relative Taylor location', width, F(1))
    ranges = [('high', short, tail, 4, split-4),
              ('low',  width, split, 4, tau-5),
              ('low, cancellation', width, split, 3, tau-4)]
    for case, w, bound, k, deriv in ranges:
        required = w-loss
        taylor = bound - 5 + 5*w
        margin(case+' Taylor phase', harmonic+taylor, F(0))
        exps = (harmonic-delta+w, (-delta-deriv)/k, 4*harmonic)
        for i, value in enumerate(exps, 1):
            margin(case+' counting term '+str(i), value, required)
        print(case, 'required', required, 'upper exponents', *exps)
    assert strict['Baker threshold'] == F('0.0000533')
    print(len(strict), 'strict inequalities. Smallest margin:',
          min(strict, key=strict.get), min(strict.values()))


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def reversal():
    removed = [157,179,211]
    added = [151,173,227]
    assert all(map(prime, removed+added)) and set(removed).isdisjoint(added)
    assert prod(removed) == 5929733 < 5929921 == prod(added)
    assert prod(p-1 for p in removed) == 5831280 > 5830800 == prod(p-1 for p in added)
    def values(powers):
        n = prod(p**e for p,e in powers.items())
        phi = prod((p-1)*p**(e-1) for p,e in powers.items() if e)
        return n,phi
    count = 0
    for exps in product(range(1,5),repeat=3):
        for k in range(5):
            before = dict(zip(removed,exps))
            before.update({2:k,3:1,5:2})
            after = {p:e-int(p in removed) for p,e in before.items()}
            after.update({p:1 for p in added})
            n,phin = values(before)
            m,phim = values(after)
            assert n < m and phin > phim
            count += 1
    print(count, 'exact totient decreases, including repeated prime divisors')


def all_families():
    # Members of a family are encoded as bit masks of its four labels.
    ground = 4
    universe = range(1 << ground)
    subsets = [[j for j in universe if (j & s) == j] for s in universe]
    # For each candidate shattered set, record which family members have
    # each possible trace there. A shattered set needs every trace.
    traces = [[sum(1 << j for j in universe if j & s == v) for v in subsets[s]]
              for s in universe]
    bounds = [sum(comb(ground,j) for j in range(d+1)) for d in range(ground+1)]
    total = 1 << (1 << ground)
    for family in range(total):
        sh = [s for s in universe if all(family & m for m in traces[s])]
        dim = max((s.bit_count() for s in sh), default=0)
        assert family.bit_count() <= len(sh) <= bounds[dim]
    print(total, 'set families on four labels checked exhaustively')


def denominator_count():
    # Integer form of the divisor grouping used to estimate sum gcd(Q,h)^(1/4).
    total = 0
    for q in range(1,101):
        for d in range(1,q+1):
            if q % d:
                continue
            for H in range(1,65):
                a = sum(gcd(q,h)==d for h in range(1,H+1))
                assert a*d <= H
                total += 1
    print(total, 'divisor grouping inequalities')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('Run without -O')
    power_checks()
    reversal()
    all_families()
    denominator_count()
    print('OK')
