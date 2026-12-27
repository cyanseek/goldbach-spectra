"""Interval checks for the constant-height theorem in Gaussian.md.

Uses the zero verifier from certify.py. It does not read a list of primes,
a root table or data from the other experiments. Run without -O.
"""
import json
from math import isqrt
import flint
from certify import critical_roots, zero_count, arb, acb, dirichlet_char, units, ctx, EPS


if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def prime(a):
    return a >= 2 and all(a % d for d in range(2, isqrt(a) + 1))


def check(s):
    assert s >= 6
    q = 1 << s
    M = q // 8
    m, L, T = 2*M, 4*M, 8
    x = arb(M).log()
    B = x/M**2
    ztail = 34 * x**2 / arb(M)**(arb(63)/8)
    alias = B * 119/880
    assert ztail < B/256
    # The last summand includes the full additional mean packet error.
    err = alias + B/256 + B/64
    assert err * 3/2 < B*15/64

    def packet(t):
        z = acb(arb(1)/2, arb(t, EPS))
        return (arb.pi()*x/2).sqrt() * (x*z**2/8).exp()

    def scale(a):
        t = arb(a).log()
        return (-2*t**2/x).exp()*t

    chars = {j: dirichlet_char(q, j) for j in units(q)}
    chars = {j:c for j,c in chars.items() if c.is_primitive() and c.parity()}
    assert len(chars) == M
    measured, rows = {}, []
    for j,c in chars.items():
        if j in measured:
            continue
        mate = pow(j, -1, q)
        assert mate in chars and j != mate
        e = int(c.group().exponent())
        assert all((int(c.chi_exponent(a)) + int(chars[mate].chi_exponent(a))) % e == 0
                   for a in units(q))
        roots = critical_roots(q, j, T)
        assert len(roots) == zero_count(chars[mate], T)
        v = -sum(map(packet, roots), acb(0))
        measured[j], measured[mate] = v, v.conjugate()
        rows.append(dict(index=j, mate=mate, roots=len(roots),
                         packet=[str(v.real), str(v.imag)]))
    assert set(measured) == set(chars)

    inverse = {}
    for a in range(3, m, 2):
        w = sum((chars[j](a).conjugate()*v for j,v in measured.items()), acb(0))/M
        assert w.imag.contains(0)
        assert sum((c(a) for c in chars.values()), acb(0)).contains(0)
        inverse[a] = w.real

    checks, accepted = [], {2}
    for a in range(3, M+1, 2):
        b = pow(a, -1, L)
        b = min(b, L-b)
        assert b in inverse
        eps = {1:1, q-1:-1, 1+L:-1, L-1:1}[(a*b) % q]
        assert all(c(a*b).real.contains(eps) and c(a*b).imag.contains(0)
                   for c in chars.values())
        weight = scale(a)
        assert a == M or weight > B
        gain = arb(a*b)/(a*b - 1)
        score = (inverse[a] - eps * inverse[b]/b) * gain/weight
        radius = (1 + arb(1)/b) * gain*err/weight
        full = score + arb(0, radius)
        assert radius < arb(15)/64
        assert full > arb(3)/4 or full < arb(3)/4
        if full > arb(3)/4:
            accepted.add(a)
        checks.append(dict(a=a, b=b, sign=eps, truncated=str(score),
                           full=str(full), selected=a in accepted))

    # This comparison is made only after all decisions have been fixed.
    reference = {a for a in range(M+1) if prime(a)}
    assert reference == accepted
    counts = []
    for n in range(M+1):
        actual = sorted(a for a in accepted if n-a in accepted)
        expected = [a for a in range(n+1) if prime(a) and prime(n-a)]
        assert actual == expected
        counts.append(len(actual))
    terms = sum(row["roots"] for row in rows)
    return dict(q=q, M=M, T=T, characters=len(chars), roots_checked=terms,
                terms=2*terms, ztail=str(ztail), alias=str(alias),
                noise=str(B/64), primes=sorted(accepted), count_by_sum=counts,
                rows=rows, checks=checks)


if __name__ == "__main__":
    print(json.dumps(dict(flint=flint.__version__, precision=ctx.prec,
                          cases=[check(s) for s in (6, 7, 8, 9)]), indent=2))
