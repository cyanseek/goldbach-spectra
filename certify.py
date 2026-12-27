"""Small rigorous demonstrations of the finite-height Goldbach formula.

Use python -B certify.py and keep assertions enabled. python-flint/Arb carries
the proof enclosures. SciPy only proposes root brackets, verified before use.
"""
from functools import cache
from math import gcd, isqrt, comb, factorial, log, pi, sqrt
from fractions import Fraction
import json
import os
from pathlib import Path

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
from scipy.special import loggamma
from scipy.optimize import brentq
import flint
from flint import acb, arb, ctx, dirichlet_char

if not __debug__:
    raise SystemExit("Assertions are required. Run without -O or PYTHONOPTIMIZE.")

ctx.threads = 1
ctx.prec = 88


def units(q):
    return [n for n in range(1, q+1) if gcd(n, q) == 1]


def induce(chi):
    """Find the primitive character, comparing exact rational phases."""
    q, d = int(chi.modulus()), int(chi.conductor())
    assert q % d == 0

    def phase(c, n):
        return Fraction(int(c.chi_exponent(n)), int(c.group().exponent())) % 1

    for a in units(d):
        c = dirichlet_char(d, a)
        if c.is_primitive() and all(phase(c, n) == phase(chi, n) for n in units(q)):
            return d, a
    raise AssertionError("Missing inducing character")


def horizontal_arg(c, t):
    """Start at Re=2, L in the right half-plane, and continue along a horizontal.

    Each accepted subsegment maps strictly into a rotated open right half-plane,
    so the endpoint ratio contributes its principal argument. This also excludes
    a zero on the entire horizontal segment. All abscissae are exact dyadics.
    """
    def L(x):
        return acb(x, t).dirichlet_l(c)

    def segment(x, y, f, g, depth):
        assert depth <= 36
        z = (x+y)/2
        v = L(z)
        enclosure = L(arb(z, (x-y)/2))
        if (enclosure * v.conjugate()).real > 0 and not (g/f).imag.contains(0):
            return (g/f).arg()
        if (enclosure * v.conjugate()).real > 0 and (g/f).real > 0:
            return (g/f).arg()
        return segment(x, z, f, v, depth+1) + segment(z, y, v, g, depth+1)

    y2, y0 = L(2), L(.5)
    assert y2.real > 0
    return y2.arg() + segment(2., .5, y2, y0, 0)


def zero_count(c, T):
    """Argument principle on [-1,2] x [-T,T], accounting for the pole of zeta."""
    assert c.is_primitive()
    a = c.parity()
    q = int(c.modulus())
    v = acb(arb(.5+a)/2, arb(T)/2).lgamma().imag
    delta = (arb(q)/arb.pi()).log()*T + 2*v
    delta += horizontal_arg(c, T)-horizontal_arg(c, -T)
    count = delta/arb.pi() + (2 if q == 1 else 0)
    assert count.rad() < arb('0.01')
    z = count.unique_fmpz()
    assert z is not None
    return int(z)


def guesses(c, T, step):
    """Non-rigorous sign scan by Euler--Maclaurin, used only to propose brackets."""
    q = int(c.modulus())
    periods = int(T/2)+24
    v = np.array([complex(c(j)) for j in range(1, q+1)])
    terms = np.arange(1, q*periods+1)
    mask = (v[(terms-1) % q] != 0)
    logs = np.log(terms[mask])
    coeff = v[(terms[mask]-1) % q]
    x = periods*q + np.arange(1, q+1)
    em = [1/12, -1/720, 1/30240, -1/1209600, 1/47900160,
          -691/1307674368000, 1/74724249600, -3617/10670622842880000]
    tau = v @ np.exp(2j*pi*np.arange(1,q+1)/q)
    root_phase = .5*np.angle(tau/((1j)**int(c.parity())*sqrt(q)))

    def hardy(t):
        t = np.atleast_1d(t)
        s = (.5+1j*t)[:, None]
        terms0 = np.exp(-s*logs) @ coeff
        tail, rise = x/q/(s-1) + .5, s*(q/x)
        for k, factor in enumerate(em, 1):
            tail = tail + factor*rise
            rise *= (s+2*k-1)*(s+2*k)*(q/x)**2
        z = terms0 + (np.exp(-s*np.log(x))*tail) @ v
        angle = (loggamma(.25+int(c.parity())/2+.5j*t).imag + .5*t*log(q/pi) - root_phase)
        return (np.exp(1j*angle)*z).real

    # Reality permits reflection; a zero at zero would need a separate test.
    lo = 0 if c.is_real() else -T
    grid = np.linspace(lo, T, int((T-lo)/step)+1)
    vals = np.concatenate([hardy(g) for g in np.array_split(grid, 1+len(grid)//128)])
    approx = [brentq(lambda s: hardy(s)[0], grid[j],grid[j+1],xtol=1e-12)
              for j in np.flatnonzero(np.diff(np.sign(vals)))]
    return [-s for s in approx[::-1]] + approx if c.is_real() else approx


EPS = 2.0**-33


@cache
def critical_roots(d, a, T):
    c = dirichlet_char(d, a)
    count = zero_count(c, T)
    for step in [.12, .04, .012]:
        roots = guesses(c, T, step)
        if len(roots) == count:
            break
    assert len(roots) == count, (d, a, len(roots), count)
    previous = arb(-T)
    for root in roots:
        u, v = arb(root)-EPS, arb(root)+EPS
        assert u.is_exact() and v.is_exact() and previous < u and v < T
        zu, zv = c.hardy_z(u), c.hardy_z(v)
        assert zu.imag.contains(0) and zv.imag.contains(0) and zu.real*zv.real < 0
        previous = v
    return tuple(roots)


class Window:
    def __init__(self, N):
        self.N = N
        self.L = arb(N).log()
        self.M = (2*N-1).bit_length()
        self.r = self.M + 6
        self.T = 24*self.r
        self.a, self.b = arb(1)/2, self.L + arb(1)/6
        self.lo, self.hi = arb(1)/3, self.L + arb(1)/3

    def cdf(self, t, piece):
        return sum((-1)**j*comb(self.r, j)*(t-j)**self.r
                   for j in range(piece+1))/factorial(self.r)

    def weight(self, n):
        assert n >= 2
        if n <= self.N:
            return arb(1)
        if 2*n >= 3*self.N:
            return arb(0)
        t = 3*self.r*(self.hi - arb(n).log())
        if t < 0:
            return arb(0)
        assert t > 0
        m = int(t.floor().unique_fmpz())
        assert m <= self.r-1
        return self.cdf(t, m)

    @cache
    def transform(self, k, height):
        # Integral in the real Laplace parameter for the 1/x factor.
        # The proposed root midpoint is an exact binary64 number.
        s = acb(.5, height)/k
        r = self.r

        def integrand(t, _analytic):
            z = s-t
            return ((self.b*z).exp()-(self.a*z).exp())/z * (1j*z/(6*r)).sinc()**r

        assert abs(height) > EPS and arb(height).is_exact()
        value = acb.integral(integrand, 0, 108, rel_tol=2.0**-38, abs_tol=2.0**-38)
        # Absolute transform slope <= integral of exp(x) dx on the support.
        # For t >= 108, integrate exp(-t/3) first, then exp(x).
        error = arb(EPS)/k + 3*arb(-36).exp()
        rad = arb(0, (2*self.N*error).upper())
        value += acb(rad, rad)
        assert value.is_finite()
        return value

    @cache
    def real_terms(self, k, case):
        # Principal pole, or the sum over the trivial zeros -m,-m-2,....
        assert case in (-1, 0, 1, 2)
        r = self.r

        def g(x):
            if case == -1:
                return (x/k).exp()/x
            return (-case*x/k).exp()/x / (1-(-2*x/k).exp())

        def integral(f, a, b):
            return acb.integral(f, a, b, rel_tol=2.0**-44, abs_tol=2.0**-44)

        total = integral(lambda x, _: g(x), arb(2)/3, self.L)
        for m in range(r):
            def piece(t, _, m=m):
                y = t/(3*r)
                return self.cdf(t, m)*(g(self.lo+y)+g(self.hi-y))/(3*r)
            total += integral(piece, m, m+1)
        assert total.is_finite() and total.imag.contains(0)
        return total.real


def prime(p):
    return p >= 2 and all(p % n for n in range(2, isqrt(p)+1))


def moebius(k):
    assert k > 0
    primes = [p for p in range(2, k+1) if k % p == 0 and prime(p)]
    return 0 if any(k % (p*p) == 0 for p in primes) else (-1)**len(primes)




def linear_lift(w, data):
    """Use k=1 only. This map never calls a primality test on a candidate label."""
    q = 2*w.N
    labels = [n for n in units(q) if n >= 2 and 2*n < 3*w.N]
    chars = [dirichlet_char(q, a) for a in units(q)]
    assert len(chars) == len(data)
    base = {n:sum(y*chi(n).conjugate() for y, chi in zip(data, chars))/len(chars)
            for n in labels}
    lifted = base.copy()
    for k in range(2, w.M+1):
        for n in labels:
            m = n**k
            if m in lifted:
                assert n <= w.N and w.weight(n) == 1
                lifted[m] += moebius(k)*w.weight(m)*base[n]/k
    y = [sum(lifted[n]*chi(n) for n in labels) for chi in chars]
    return (sum(chi(w.N-1).real*abs(a)**2 for chi, a in zip(chars, y))/len(chars)
            + int(prime(w.N//2)))


def spectral_count(N):
    assert N >= 4 and N % 2 == 0
    w = Window(N)
    q = 2*N
    pdiv = [p for p in range(2, q+1) if q % p == 0 and prime(p)]
    records = {}
    active = [k for k in range(1, w.M+1) if moebius(k) and 2*3**k < 3*N]
    error = arb(90*N*len(active))/4**w.r
    assert error < 1/(16*arb(N).sqrt())
    rad = arb(0, error.upper())

    @cache
    def primitive_sum(d, a, k):
        c = dirichlet_char(d, a)
        T = k*w.T
        roots = critical_roots(d, a, T)
        value = -sum(w.transform(k, t) for t in roots)
        if d == 1:
            value += w.real_terms(k, -1)-w.real_terms(k, 2)
        else:
            value -= w.real_terms(k, int(c.parity()))
        for p in pdiv:
            j = 1
            while 2*p**(k*j) < 3*N:
                value -= c(p)**j * w.weight(p**(k*j))/j
                j += 1
        records[f"{d}/{a}/{k}"] = len(roots)
        return value

    approx, enlarged = arb(0), arb(0)
    raw = []
    for a in units(q):
        chi = dirichlet_char(q, a)
        val = acb(0)
        for k in active:
            psi = dirichlet_char(q, pow(a, k, q))
            assert all((psi.chi_exponent(n)-k*chi.chi_exponent(n)) % chi.group().exponent() == 0
                       for n in units(q))
            d, u = induce(psi)
            term = primitive_sum(d, u, k)
            if k == 1:
                raw.append(term)
            val += moebius(k)*term/k
        sign = chi(N-1)
        assert sign == 1 or sign == -1
        approx += sign.real*abs(val)**2
        enlarged += sign.real*abs(val+acb(rad, rad))**2
    bit = int(prime(N//2))
    approx = approx/len(units(q)) + bit
    enlarged = enlarged/len(units(q)) + bit
    linear_approx = linear_lift(w, raw)
    raw_rad = arb(0, (arb(90*N)/4**w.r).upper())
    linear = linear_lift(w, [y+acb(raw_rad, raw_rad) for y in raw])
    answer = enlarged.unique_fmpz()
    assert answer is not None and enlarged.rad() < arb('.25'), enlarged
    assert linear.unique_fmpz() == answer and linear.rad() < arb('.25')
    answer = int(answer)
    # Independent arithmetic count only after the spectral enclosure.
    actual = sum(prime(p) and prime(N-p) for p in range(2, N-1))
    assert actual == answer
    return dict(N=N, modulus=q, M=w.M, r=w.r, T=w.T, channels=active,
                diagonal=bit, primitive_counts=records, zero_terms=sum(records.values()),
                truncation_error_per_character=str(error), truncated_value=str(approx),
                enclosing_count=str(enlarged), low_only_terms=sum(v for s,v in records.items() if s.endswith('/1')),
                low_only_truncated=str(linear_approx), low_only_enclosing=str(linear),
                integer=answer, direct=actual)


if __name__ == "__main__":
    results = []
    for N in [4, 6, 8, 10, 12]:
        record = spectral_count(N)
        print(json.dumps(record, indent=2), flush=True)
        results.append(record)
    text = json.dumps(dict(flint=flint.__version__, precision=ctx.prec, roots_radius=EPS,
                           rows=results), indent=2)
    Path(__file__).with_name("certificates.json").write_bytes((text+"\n").encode("utf-8"))
