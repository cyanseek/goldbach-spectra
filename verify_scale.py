"""Verify the limiting linear inequalities in VCScale.md with rational arithmetic.

All margins are affine functions on a compact three-dimensional polytope.
Enumerating its vertices suffices for their minima. The comparison with
eta > 0 is then by continuity, with the two deliberately tied exponents
checked separately. Python 3.10+ with no external packages.
"""
from fractions import Fraction as F
from itertools import combinations


LO, HI = F(1,2), F(21,40)


def astar(t):
    return max((2+8*t)/25, 82*t/173)


def domain(t, a, v):
    r = t-2*a
    return (t-LO, HI-t, a-(2+8*t)/25, a-82*t/173, F(1,4)-a, r,
            v-F(1,5), v-8*r, (F(9,2)*a-r)/5-v)


def margins(t, a, v):
    w, r = t-a, t-2*a
    tau, d = 5-F(9,2)*a, a/2
    return {
        "alpha minimum": a-F('0.24'),
        "density exponent": F('0.028')-r,
        "width minimum": w-F('0.24'),
        "width maximum": F('0.285')-w,
        "fourth coefficient": F('4.5')*a-1-4*r,
        "short block feasibility": F('4.5')*a-41*r,
        "short block floor": F('4.5')*a-r-1,
        "shorter exponent": w-v,
        "short exponent upper": F('0.225')-v,
        "tolerance": d-F('0.119'),
        "Fejer central arc": d-r,
        "split": F('3.3')-(tau-1),
        "tail beyond split": tau-F('3.3'),
        "Taylor low": 5-F('3.3')-5*w-r,
        "Taylor high": 5-tau-5*v-r,
        "Weyl threshold": v/8-r,
        "common rational uniqueness": 3*v-9*r,
        "coefficient error": 3*v-8*r,
        "coefficient size": 4-tau-4*r,
        "residue class first term": d-2*r,
        "residue class last term": v-5*r,
        "residue class high middle term": v-r-(F('0.7')-d)/4,
        "residue class low cubic exponent": (1-4*a)/3,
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


def main():
    assert astar(LO) == F(6,25)
    assert astar(HI) == F(861,3460) < F('0.249')
    assert 9*HI/173 == F(189,6920) < F('0.028')
    vs = vertices()
    by_end = {t:[x for x in vs if x[0] == t] for t in (LO,HI)}
    for t,sl in by_end.items():
        assert sl
        center = tuple(sum(row[i] for row in sl)/len(sl) for i in range(3))
        assert min(domain(*center)[2:]) > 0
        assert min(row[1] for row in sl) == astar(t)
    names = list(margins(*vs[0]))
    for name in names:
        assert min(margins(*x)[name] for x in vs) >= 0, name
        # At each fixed t, only the a,v boundary is excluded. At strict a,v
        # a nonnegative affine function could vanish only if identically zero
        # on that slice. Positivity at one point on each endpoint slice rules
        # this out, by interpolation of the two points.
        assert all(max(margins(*x)[name] for x in sl)>0 for sl in by_end.values()), name
    for _,a,_ in vs:
        eta = F(1,10**6)
        d, tau = a/2-eta, 5-F(9,2)*a+2*eta
        assert 2*d+eta == a-eta
        assert (5-tau-d)/4 == a-eta/4
        assert (4-tau-d)/3 == (4*a-1-eta)/3
    print('Endpoint exponents', astar(LO), astar(HI))
    print(len(vs),'vertices,',len(names),'affine margins, 3 eta identities')
    print('OK')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
