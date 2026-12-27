"""Certify the quarter-sector inversion using just the nontrivial zeros.

Requires the same packages as certify.py. The finite reconstruction sees the
zero data, the modulus and the cutoff. Trial division is a separate check.
"""
import json
from math import isqrt
from certify import critical_roots, zero_count, arb, acb, dirichlet_char, units, ctx, EPS
import flint

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def prime(a):
    return a >= 2 and all(a % d != 0 for d in range(2, isqrt(a)+1))


def enclosure(v):
    return [str(v.real), str(v.imag)]


def certify(s, X):
    q = 2**s
    m = q//4
    assert s >= 6 and 3 <= X and 3*X <= m
    r = (s+1)//2 + 5
    T = 8*r
    cut = arb(X).log()+arb(1)/2
    a0 = arb(7)/12
    shift = arb(1)/(2*r)
    budget = arb(11)/1024
    assert 44*m*1024 <= 11*4**r
    assert arb(13)/12 < arb(3).log() and arb(X).log()+1 < arb(m).log()

    def packet(t):
        z = acb(arb(1)/2, arb(t, EPS))
        h = shift*z
        return (((cut*z).exp()-(a0*z).exp())/z) * (h.sinh()/h)**r

    # Compute and certify one representative per conjugate pair.
    # Conjugation of the L-series conjugates its zeros and its transform.
    chars = {j: dirichlet_char(q, j) for j in units(q)}
    chars = {j:c for j,c in chars.items() if c.is_primitive() and c.parity()}
    assert 4*len(chars) == q//2
    data = {}
    rows = []
    terms = 0
    for j,c in chars.items():
        if j in data:
            continue
        mate = pow(j, -1, q)
        assert mate in chars and j != mate
        assert all((int(c.chi_exponent(n))+int(chars[mate].chi_exponent(n)))
                   % int(c.group().exponent()) == 0 for n in units(q))
        roots = critical_roots(q,j,T)
        count = len(roots)
        assert count == zero_count(chars[mate],T)
        z = -sum(map(packet, roots),acb(0))
        rows.append(dict(index=j, conjugate=mate, zeros=count, packet=enclosure(z)))
        terms += 2*count
        data[j] = z
        data[mate] = z.conjugate()
    assert set(data) == set(chars)
    accepted = {2}
    checks = []
    for a in range(3, X+1, 2):
        y = sum((chars[j](a).conjugate()*w for j,w in data.items()),acb(0))/len(chars)
        score = y.real + arb(0,budget)
        assert y.imag.contains(0)
        threshold = 3*arb(a).log()/4
        assert score > threshold or score < threshold
        if score > threshold:
            accepted.add(a)
        checks.append(dict(a=a,score=str(score),above=a in accepted))
    reference = {a for a in range(X+1) if prime(a)}
    assert reference == accepted
    counts = []
    for n in range(X+1):
        actual = sorted(a for a in accepted if n-a in accepted)
        expected = [a for a in range(n+1) if prime(a) and prime(n-a)]
        assert actual == expected
        counts.append(len(actual))
    return dict(q=q,X=X,r=r,T=T,characters=len(chars),terms=terms,
                certified_roots=terms//2,by_conjugation=terms//2,
                count_by_sum=counts,primes=sorted(accepted),rows=rows,checks=checks)


if __name__ == "__main__":
    print(json.dumps(dict(flint=flint.__version__, precision=ctx.prec,
                          cases=[certify(6,5),certify(7,10),certify(8,21)]),indent=2))
