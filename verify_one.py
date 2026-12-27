"""Interval checks of the single-sample recovery theorem.

Requires Python 3 and python-flint 0.9.0. No network access, private inputs, or
precomputed prime table. The prime oracle is used only to check the output.
"""
from math import gcd
import json
import sys

import flint
from flint import acb, arb, ctx, dirichlet_char, fmpz


if not __debug__:
    raise SystemExit("Enable assertions for verification.")


def verify(q):
    if q < 8 or q & (q - 1):
        raise ValueError("Choose a power of two at least eight.")
    units = list(range(1, q, 2))
    phi = len(units)
    radius = 1 / (4 * arb(q) ** 2)
    threshold = arb(7) / 8
    target = q // 2 - 1
    chars = [dirichlet_char(q, b) for b in units]
    assert sorted(x.number() for x in chars) == units

    # Each query uses the indicated character modulo q, including any
    # imprimitive ones. The argument 2 is exact in Arb.
    logvalues = []
    for chi in chars:
        value = acb(2).dirichlet_l(chi)
        assert value.real > 0
        logvalues.append(value.log())
    centers = [v.mid() for v in logvalues]
    slack = arb(255) / 256
    coherent = [v - slack * radius * chi(target) for v, chi in zip(centers, chars)]
    concentrated = centers.copy()
    concentrated[0] += slack * radius * phi
    if phi > 1:
        assert abs(concentrated[0] - logvalues[0]) > radius

    scenarios = {}
    for label, data in (("rounded", centers), ("coherent", coherent),
                        ("one_character", concentrated)):
        used = sum(abs(x-y) for x, y in zip(data, logvalues))
        assert used < phi * radius
        scenarios[label] = dict(data=data, budget_fraction=used/(phi*radius),
                                primes={2}, scores={}, largest_error=arb(0))

    for a in range(1, q // 2 + 1, 2):
        assert gcd(a, q) == 1
        weights = [chi(pow(a, -1, q)) for chi in chars]

        def invert(values):
            return sum(x*y for x, y in zip(values, weights)).real * (a*a) / phi

        exact = invert(logvalues)
        for run in scenarios.values():
            x = invert(run["data"])
            assert x < threshold or x > threshold
            if x > threshold:
                run["primes"].add(a)
            run["scores"][a] = x
            err = (x-exact).abs_upper()
            assert err < arb(1)/16
            if err > run["largest_error"]:
                run["largest_error"] = err

    # Independent verification. Nothing above uses primality to decode a
    # sample, apart from the public convention that the only even prime is 2.
    oracle = {p for p in range(q//2+1) if fmpz(p).is_prime()}
    expected = {n: {p for p in oracle if p <= n and n-p in oracle}
                for n in range(q//2+1)}
    rows = {}
    for label, run in scenarios.items():
        found = run["primes"]
        assert found == oracle
        for n, truth in expected.items():
            assert {p for p in found if p <= n and n-p in found} == truth
        margins = [abs(v-threshold).lower() for v in run["scores"].values()]
        assert all(t > arb(1)/16 for t in margins)
        rows[label] = dict(budget_fraction=str(run["budget_fraction"]),
                           max_query_error_bound=str(run["largest_error"]),
                           min_margin_lower_bound=str(min(margins)))
    return dict(q=q, samples=phi, max_target=q//2, targets=len(expected),
                decoded_primes=len(oracle), ordered_pairs=sum(map(len, expected.values())),
                diagnostics=rows)


if __name__ == "__main__":
    ctx.prec = 112
    ctx.threads = 1
    moduli = [int(x) for x in sys.argv[1:]] or [8, 16, 32, 64, 128, 256, 512, 1024]
    print(json.dumps(dict(python_flint=flint.__version__, precision_bits=ctx.prec,
                          checks=[verify(q) for q in moduli]), indent=2))
