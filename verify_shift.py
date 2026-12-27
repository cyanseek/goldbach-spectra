"""Exact exponent and finite arithmetic checks for VCShift.md."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd


def domain(a, r, v):
    # The single permitted closed face besides r=0 is 2a+r=21/40.
    # Margins not constrained by this face are tested uniformly by
    # enlarging it to 2a+r < 0.5251 (real parameters give <=0.525).
    return (r, a-F('0.238'), F('0.25')-a, F('0.5251')-2*a-r,
            9*a-64*r, F('4.5')*a-1-3*r,
            v-F('0.2'), v-8*r, 9*a/8-v, a+r-v)


def margins(a, r, v, eta=F(0)):
    d, w = a/2-eta, a+r
    tau = 5-F('4.5')*a-3*r+3*eta
    return {
        'density loss': F('0.035')-r,
        'window width': F('0.28')-w,
        'low cutoff': F('3.55')-(tau-1),
        'high cutoff': tau-F('3.55'),
        'Taylor low': 5-F('3.55')-5*w-r-eta,
        'Fejer low': d-r-eta,
        'BCS quartic': w/8-r-eta,
        'uniqueness low': 3*w-9*(r+eta),
        'coefficient error low': 3*w-4*(r+eta)-4*r,
        'zero coefficient low': 4-tau-eta-4*r,
        'first strip': d-2*r-eta,
        'last strip': w-r-4*(r+eta),
        'third derivative': a-(4-tau-d)/3,
        'shift range': v-r-eta,
        'Taylor high': 5-4*v-r-eta-2*r-eta-tau-eta,
        'Fejer high': d-2*r-eta,
        'BCS cubic': v/4-2*r-eta,
        'uniqueness high': 3*v-15*r-8*eta,
        'coefficient error high': 3*v-12*r-3*eta,
        'zero coefficient high': 4-tau-eta-6*r,
        'coefficient contradiction': 3*v-6*r-3*eta-F('0.45'),
    }


def solve3(rows):
    a = [list(row) for row in rows]
    for j in range(3):
        pivot = next((i for i in range(j,3) if a[i][j]),None)
        if pivot is None:
            return None
        a[j],a[pivot] = a[pivot],a[j]
        a[j] = [x/a[j][j] for x in a[j]]
        for i in range(3):
            if i != j:
                a[i] = [x-a[i][j]*y for x,y in zip(a[i],a[j])]
    return tuple(row[3] for row in a)


def vertices():
    origin = [F(0)]*3
    base = domain(*origin)
    axes = [domain(*(F(i==j) for i in range(3))) for j in range(3)]
    lines = [tuple(v-b for v in coords)+(-b,) for b, *coords in zip(base,*axes)]
    out = set()
    for eq in combinations(lines,3):
        x = solve3(eq)
        if x is not None and min(domain(*x)) >= 0:
            out.add(x)
    return sorted(out)


def check_exponents():
    lo, hi = F(1,2), F(21,40)
    assert (2+6*lo)/21 == F(5,21) > 64*lo/137
    assert (2+6*hi)/21 < 64*hi/137 == F(168,685) < F('0.246')
    assert 73*hi/137 < F('0.28') and 9*hi/137 < F('0.035')
    vs = vertices()
    zero = [x for x in vs if x[1]==0]
    assert zero
    names = list(margins(*vs[0]))
    for name in names:
        # Affine margins are nonnegative by the vertex test and positive
        # at some point on r=0. Therefore they are strictly positive on the
        # relative interior of r=0 and in the interior of the whole region.
        assert min(margins(*x)[name] for x in vs) >= 0, name
        assert max(margins(*x)[name] for x in zero) > 0, name
    a = F('0.2453')
    r0, eta = hi-2*a, F(1,10**6)
    vals = []
    # The two breakpoints and the endpoints of the midpoint path in (2).
    for r in [F(0), F(1,40), a/8, r0]:
        assert 0 <= r <= r0
        v = (max(F(1,5),8*r)+min(a+r,9*a/8))/2
        assert min(domain(a,r,v)[1:]) > 0
        vals.extend(margins(a,r,v,eta).values())
    assert min(vals) > 0
    print('Endpoint exponents', F(5,21), F(168,685))
    print(len(vs),'vertices,',len(names),'affine margins')
    print('Concrete path alpha=0.2453, eta=0.000001, least listed margin',min(vals))


def check_divisors():
    n = 0
    for q in range(1,257):
        for u in range(1,33):
            for g in range(1,33):
                assert gcd(q,g*u) <= gcd(q,g)*gcd(q,u)
                n += 1
            # Compare coefficients of each d^(1/3) before weighting.
            for d in range(1, min(q,u)+1):
                if q % d == 0:
                    count = sum(gcd(q,j)==d for j in range(1,u+1))
                    assert count*d <= u
    print('Exact double gcd comparisons',n)


def check_pairs():
    n = 0
    for w in range(1,12):
        for mask in range(1<<w):
            s = [j for j in range(w) if mask & (1<<j)]
            for g in range(1,w+1):
                blocks = (w+g-1)//g
                pairs = sum(j-i<=g for i,j in combinations(s,2))
                assert blocks*(2*pairs+len(s)) >= len(s)**2
                n += 1
    print('Exact interval pair counts',n)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    check_exponents()
    check_divisors()
    check_pairs()
    print('OK')
