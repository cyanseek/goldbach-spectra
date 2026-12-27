"""Rational parameter tests for VCDescent.md. No external packages needed."""
from fractions import Fraction as F
from itertools import combinations


def domain(a, r, v):
    # A slight enlargement independent of the original theta.
    return (r, a-F('0.236'), F('0.25')-a, 9*a-76*r,
            v-F('0.2'), v-8*r, (F('4.5')*a+2*r)/5-v)


def margins(a, r, v, eta=F(0)):
    d, w = a/2-eta, a+r
    tau = 5-F('4.5')*a-3*r+3*eta
    return {
        'density loss': F('0.030')-r,
        'window upper bound': F('0.28')-w,
        'block nesting': w-v,
        'tolerance': d-F('0.117'),
        'lower split': F('3.3')-(tau-1),
        'upper split': tau-F('3.3'),
        'Taylor low': 5-F('3.3')-5*w-r-eta,
        'Taylor high': 5-tau-eta-5*v-r-eta,
        'Fejer central arc': d-r-eta,
        'Weyl threshold': v/8-r-eta,
        'uniqueness': 3*v-9*(r+eta),
        'rational error': 3*v-4*(r+eta)-4*r,
        'fourth coefficient': 4-tau-eta-4*r,
        'first strip term': d-2*r-eta,
        'last strip term': v-r-4*(r+eta),
        'high fourth derivative': v-r-(F('0.7')-d)/4,
        'low third derivative': a-(4-tau-d)/3,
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
    for t,goal in [(F(1,2),F(38,161)), (F(21,40),F(57,230))]:
        assert 76*t/161 == goal
        assert 9*goal == 76*(t-2*goal)
        assert F('0.236') < goal < F('0.248')
    vs = vertices()
    assert vs
    names = list(margins(*vs[0]))
    zero = [x for x in vs if x[1]==0]
    assert zero
    for name in names:
        # Each affine margin is nonnegative on the closure by the vertex
        # bound, and positive somewhere on the face r=0. Hence strictly
        # positive in the interior and on the relative interior of that face.
        assert min(margins(*x)[name] for x in vs) >= 0, name
        assert max(margins(*x)[name] for x in zero) > 0, name
    eta = F(1,10**6)
    for a,r,_ in vs:
        d, w, rho = a/2-eta, a+r, eta/4
        tau = 5-F('4.5')*a-3*r+3*eta
        assert 2*d+eta == a-eta
        assert (4-tau-d)/3 == (4*a-1+3*r-2*eta)/3
        assert 5-tau-d-3*(w-2*rho) == a-eta/2
        if r == 0:
            assert (5-tau-d)/4 == a-eta/2
    # A concrete strictly sub-.248 choice. Checking endpoints and the
    # single breakpoint of v suffices along this piecewise affine path.
    a = F('0.2479')
    r0 = F(21,40)-2*a
    eta = F(1,10**5)
    vals = []
    for r in [F(0), F(1,40), r0]:
        v = (max(F(1,5),8*r)+(F('4.5')*a+2*r)/5)/2
        assert min(domain(a,r,v)[1:]) > 0
        vals.extend(margins(a,r,v,eta).values())
    assert min(vals) > 0
    print('Endpoint exponents', F(38,161), F(57,230))
    print(len(vs), 'vertices,', len(names), 'affine margins, 4 eta identities')
    print('Concrete path alpha=0.2479, eta=0.00001, least listed margin', min(vals))
    print('OK')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
