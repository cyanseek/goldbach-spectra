"""Local Arb tests for HighSamples.lean, using Python 3 and python-flint 0.9.0.

No table of primes is used in the decoder. E lists the public primes dividing
the modulus. The scalar zeta case needs no exceptions. Run with assertions on.
"""
from math import gcd
import json

import flint
from flint import acb, arb, ctx, dirichlet_char, fmpz


def decode(X, s, q, E, chars, sample):
    # Recursively remove only known prime powers in the required class.
    # The weight at p^k is 1/k, with k=1 included.
    known, found, margins = {}, set(), []
    for a in range(1, X+1):
        if a in E:
            accept = True
        elif gcd(a, q) != 1:
            accept = False
        else:
            b = pow(a, -1, q)
            raw = sum(c(b) * u for c, u in zip(chars, sample)).real / len(chars)
            correction = sum(known.get(n, arb(0)) for n in range(a % q, a+1, q))
            score = (raw - correction) * arb(a)**s
            delta = score - arb(3)/4
            assert delta > 0 or delta < 0
            margins.append(abs(delta).lower())
            accept = delta > 0
        if accept:
            found.add(a)
            n, k = a, 1
            assert n >= 2
            while n <= X:
                assert n not in known
                known[n] = 1 / (k * arb(n)**s)
                n, k = n*a, k+1
    assert min(margins) > arb(1)/8
    return found, min(margins)


def verify(X, q, E):
    s = 1 + (2*X + q-1)//q
    assert (s-1)*q >= 2*X
    threshold_bits = (8*X**s - 1).bit_length()
    ctx.prec = threshold_bits + 80
    tolerance = 1 / (8 * arb(X)**s)
    units = [b for b in range(1, q+1) if gcd(b, q) == 1]
    chars = [dirichlet_char(q, b) for b in units]
    assert len(set(c.number() for c in chars)) == len(units)
    values = [acb(s).zeta()] if q == 1 else [acb(s).dirichlet_l(c) for c in chars]
    assert all(v.real > 0 for v in values)
    logs = [v.log() for v in values]
    centers = [z.mid() for z in logs]
    target = max(n for n in range(1, X+1) if gcd(n, q) == 1)
    slack = tolerance * (arb(255)/256)
    coherent = [z - slack*c(target) for z, c in zip(centers, chars)]
    concentrated = centers.copy()
    concentrated[0] += len(chars) * slack

    found, margins = [], {}
    for label, data in (("rounded", centers), ("coherent", coherent),
                        ("one_character", concentrated)):
        errors = [abs(x-y) for x, y in zip(data, logs)]
        assert sum(errors) < len(chars) * tolerance
        if label == "one_character" and len(chars) > 1:
            assert errors[0] > tolerance
        primes, margin = decode(X, s, q, E, chars, data)
        found.append(primes)
        margins[label] = int((1000000*margin).floor().unique_fmpz())

    # Independent, deterministic checks after all three runs.
    oracle = {n for n in range(X+1) if fmpz(n).is_prime()}
    assert all(P == oracle for P in found)
    total = 0
    for N in range(X+1):
        truth = {p for p in oracle if N-p in oracle}
        assert all({p for p in P if N-p in P} == truth for P in found)
        total += len(truth)
    return dict(X=X, q=q, s=s, samples=len(chars), tolerance_bits=threshold_bits,
                working_bits=ctx.prec, prime_count=len(oracle), ordered_pairs=total,
                minimum_margin_millionths=margins)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    ctx.threads = 1
    cases = [(1, set()), (2, {2}), (4, {2}), (6, {2, 3}), (8, {2}),
             (16, {2}), (30, {2, 3, 5}), (32, {2}), (64, {2}), (128, {2})]
    checks = [verify(X, q, E) for X in (19, 64, 127) for q, E in cases]
    print(json.dumps(dict(python_flint=flint.__version__, checks=checks), indent=2))
