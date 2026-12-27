"""Certified finite range and analytic margins for HeightThree.md.

Default reads the dyadic centers only, never any asserted conclusion.
Pass --find for a fresh search. Run from the repository using Python >=3.10.
"""
from __future__ import annotations
import argparse
from math import isqrt
from pathlib import Path
import json
import flint
from certify import critical_roots, zero_count, arb, acb, dirichlet_char, units, ctx, EPS

if not __debug__:
    raise SystemExit("Please run without -O.")

HEIGHT = 3
A = arb(19)/20
OFF = arb(24)/1000
NOISE = arb(1)/128


def test_prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))


def root_check(c, centers):
    assert c.is_primitive() and c.parity()
    assert len(centers) == zero_count(c, HEIGHT)
    previous = arb(-HEIGHT)
    for t in centers:
        u, v = arb(t)-EPS, arb(t)+EPS
        assert u.is_exact() and v.is_exact() and previous < u and v < HEIGHT
        fu, fv = c.hardy_z(u), c.hardy_z(v)
        assert fu.imag.contains(0) and fv.imag.contains(0)
        assert fu.real*fv.real < 0
        previous = v


def packets(s, supplied):
    q = 2**s
    x = arb(q//8).log()
    chars = {j:dirichlet_char(q,j) for j in units(q)}
    chars = {j:c for j,c in chars.items() if c.is_primitive() and c.parity()}
    assert len(chars) == q//8
    waves, centers = {}, {}
    for j,c in chars.items():
        if j in waves:
            continue
        mate = pow(j,-1,q)
        assert mate != j and mate in chars
        e = int(c.group().exponent())
        assert all((int(c.chi_exponent(a))+int(chars[mate].chi_exponent(a))) % e == 0
                   for a in units(q))
        if supplied is None:
            roots = critical_roots(q,j,HEIGHT)
        else:
            roots = [float.fromhex(t) for t in supplied[str(j)]]
            root_check(c,roots)
        assert len(roots) == zero_count(chars[mate], HEIGHT)
        centers[str(j)] = [t.hex() for t in roots]
        rhos = [acb(arb(1)/2, arb(t,EPS)) for t in roots]
        v = -(arb.pi()*x/A).sqrt()*sum(((x*z**2/(4*A)).exp() for z in rhos),acb(0))
        waves[j], waves[mate] = v, v.conjugate()
    assert set(waves) == set(chars)
    if supplied is not None:
        assert centers == supplied
    return centers, chars, waves


def decode(s, supplied=None):
    q = 2**s
    M, L = q//8, q//2
    x = arb(M).log()
    B = x*(-A*x).exp()
    centers, chars, waves = packets(s,supplied)
    proj = {}
    for a in range(3,2*M,2):
        z = sum((chars[j](a).conjugate()*value for j,value in waves.items()),acb(0))/M
        assert z.imag.contains(0)
        proj[a] = z.real

    labels = {2}
    margins = []
    for a in range(3,M+1,2):
        b = pow(a,-1,L)
        b = min(b,L-b)
        assert b in proj and b >= 5
        sign = {1:1,q-1:-1,1+L:-1,L-1:1}[(a*b) % q]
        assert all(c(a*b).real.contains(sign) and c(a*b).imag.contains(0)
                   for c in chars.values())
        t = arb(a).log()
        g = t*(-A*t*t/x).exp()
        den = 1-arb(1)/(a*b)
        y = (proj[a]-OFF*B-sign*proj[b]/b)/(g*den)
        radius = (1+arb(1)/b)*B*NOISE/(g*den)
        full = y+arb(0,radius)
        if full > arb(3)/4:
            labels.add(a)
            gap = full-arb(3)/4
        else:
            assert full < arb(3)/4,(a,q,full)
            gap = arb(3)/4-full
        assert gap > arb(181)/1000
        margins.append([a,b,sign,str(full),str(gap.lower())])

    assert labels == {n for n in range(M+1) if test_prime(n)}, (q,margins,labels)
    counts = []
    for N in range(M+1):
        actual = sorted(p for p in labels if N-p in labels)
        reference = [p for p in range(N+1) if test_prime(p) and test_prime(N-p)]
        assert actual == reference
        counts.append(len(actual))
    return dict(q=q, centers=centers, roots=sum(map(len,centers.values())),
                rows=margins, labels=sorted(labels), ordered_counts=counts)


def margins():
    """Large range. Each bound below is an interval assertion."""
    M = 128
    x = arb(M).log()
    p = 2*A

    def U(a,b):
        def f(t):
            return (sum(((8*k+t)**(-p) for k in range(20)),arb(0))
                    + (152+t)**(1-p)/(8*(p-1)))
        return f(arb(a))+f(arb(b))

    assert x > 4*A and A*arb(3).log() > 1
    assert U(3,8) < arb(181)/1000 and U(4,7) < arb(133)/1000
    assert U(arb(15)/4,8) < arb(136)/1000 and U(4,arb(31)/4) < arb(136)/1000
    c = (1/(4*A*x)).exp()
    assert c < arb(1056)/1000
    assert arb(1056)/1000*U(2,8) < arb(350)/1000
    assert arb(1056)/1000*U(4,6) < arb(350)/1000
    assert (arb(2).log()/4+(1+arb(2).log())/2) < arb(103)/100
    assert arb.pi().log() > arb(11)/10
    assert 1+arb(1)/2+arb(1)/3-arb(1)/3-arb(5)/17+arb(5).sqrt()/arb(2).sqrt()/3 < 2
    assert 2/A-A > 1
    z = (2*(arb(8*M).log()+3)*(1+(-x/(4*A)).exp())/2
         *(arb.pi()/(x*A)).sqrt()*((A-2/A)*x).exp())
    assert z < arb(39)/1000
    r1 = arb(157)/1000+arb(350)/256000+arb(39)/1000+NOISE
    r2 = (arb(136)/1000+arb(181)/256000+arb(39)/1000+NOISE)/5
    r3 = (arb(350)/1000+arb(181)/256000+arb(39)/1000+NOISE)/32
    assert r1 < arb(206)/1000 and r2 < arb(37)/1000 and r3 < arb(37)/1000
    assert arb(243)/1000*511/510 < arb(244)/1000
    print("Analytic bounds passed. Zero tail per packet at M=128:",z)


def main():
    margins()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--find",action="store_true")
    opts = parser.parse_args()
    source = None if opts.find else json.loads(Path(__file__).with_name("height-three.json").read_text("utf-8"))
    checks = []
    for s in (6,7,8,9):
        supplied = None if source is None else source["cases"][s-6]["centers"]
        row = decode(s,supplied)
        checks.append(row)
        print("q",row["q"],"direct roots",row["roots"],"prime labels",len(row["labels"]),flush=True)
    if opts.find:
        output = dict(flint=flint.__version__, precision=ctx.prec, height=HEIGHT,
                      root_radius=EPS, cases=checks)
        Path("height-three.json").write_bytes((json.dumps(output,indent=2)+"\n").encode())


if __name__ == "__main__":
    main()
