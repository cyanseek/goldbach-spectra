"""Fixed inequality checks for TranslationLimit.md using python-flint 0.9.0."""

from flint import arb, ctx
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
ctx.threads = 1
ctx.prec = 128
pi = arb.pi()
T = arb(71)/100


def ten_P(s):
    return 20*s*s/(3*pi)*(1-s*s/15)


a = arb(11)/10
b = arb(5)/4
assert 1-arb(5)**2/(6*16**2) > arb("0.98")
assert 5*b/4 < pi/2
assert -(arb(11)/8).cos().log() < arb("1.64")
assert 1+(4/(arb("0.98")*a)).log() < arb("2.32")
assert ten_P(a) > arb("2.36")
assert 1+(8/(arb("0.98")*b)).log() < arb("2.88")
assert ten_P(b) > arb("2.96")
assert 4/(3*pi) > arb(4)/30*((arb(5)/4)**3-1)
L = 4*((pi*T).cosh()**(-1)+(3*pi*T).cosh()**(-1))+1/(10*T)
assert L > arb("1.000729")
print("ten-P bounds",ten_P(a).str(18),ten_P(b).str(18))
print("derivative bound factor",L.str(18))
