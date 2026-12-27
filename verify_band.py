"""Rational interval checks for GaussianBarrier.md. No zeros are assumed here."""
import flint
from flint import arb, ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

ctx.threads = 1
ctx.prec = 128
pi = arb.pi()
D, h, u, p = arb(3)/10, arb(5)/2, arb(253)/500, arb(201)/200
C = (h*u).cosh()
mu = h*(h*u).sinh()/(2+C)
c = (1-2*D*u)/mu
assert C < 2 and 0 < c < arb(669)/1000
assert 5980*arb(2).log() > 4096
assert 0 < 2*arb(2).exp()*401/2**18 < arb(1)/32
x = arb(4096)
assert (c+1/x)*h*h/(8*D) + h*h/(4*D*x) < 2
assert p-(1+2*h/x)/(4*D) > arb(4)/25
assert x.log() < (x-1)*4/25
assert 128*arb(2).exp()*(4*pi*D*x).sqrt()*(-x/200).exp() < arb(1)/64
assert (-x/500).exp() < arb(1)/3
print("python-flint", flint.__version__, "precision", ctx.prec)
print("C", C, "c", c)
for a,b,bound in [(95,150,1012),(150,170,1173),(170,185,1180)]:
    left, right = arb(a)/100, arb(b)/100
    assert 0 < h*left and h*right < 2*pi
    # cos has only a minimum inside (0, 2 pi). For fixed C' in [1,C],
    # the polynomial for |H|^2 increases in w = cos(h*t).
    for endpoint in (left, right):
        w = (h*endpoint).cos()
        for cp in (arb(1), C):
            ratio = (3+4*cp*w+cp**2+w**2).sqrt()/(2+C)
            assert 0 < ratio < 1
            value = D*left**2-c*ratio.log()
            assert value > arb(bound)/1000
            print("strip", a, b, "endpoint", endpoint, "cosh", cp, "loss", value)
assert D*(arb(185)/100)**2 > arb(101)/100
assert D*(arb(195)/100)**2 > arb(111)/100

T, v = arb(16)/25, arb(9)/10
harmonic = sum(4*(j*pi*v).sin()/(j*pi*(j*pi*T).cosh()) for j in (1,3,5))
rem = 8*(-7*pi*T).exp()/(7*pi*(1-(-2*pi*T).exp()))
lhs = v - p*(1-harmonic+rem)
assert lhs > arb(7)/10000
print("height .64 strict deficit", lhs)
T = arb(331)/500
deriv = sum(4/(j*pi*T).cosh() for j in (1,3,5))
assert deriv > arb(100019)/100000
print("height .662 derivative lower bound", deriv)
