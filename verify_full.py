"""Full-interval and out-of-range checks with local Arb interval arithmetic.

Run python -B verify_full.py. Requires python-flint 0.9.0.
"""
import json
from math import gcd, isqrt
import sys

import flint
from flint import acb, arb, ctx, dirichlet_char, fmpz


if not __debug__:
    raise SystemExit("Enable assertions for verification.")


def solve(q):
    assert q >= 4
    units = [a for a in range(1, q) if gcd(a, q) == 1]
    chars = [dirichlet_char(q, a) for a in units]
    logs = [acb(2).dirichlet_l(c).log() for c in chars]
    assert all(v.is_finite() for v in logs)
    # Concentrate 255/256 of the total budget on a single character.
    measured = [v.mid() for v in logs]
    m = len(chars)
    measured[0] -= arb(255)/256 * m / (648 * arb(q)**2)
    spent = sum(abs(x-y) for x, y in zip(measured, logs)) * (648*q*q) / m
    assert spent < 1
    edges = {}
    cutoff = arb(323)/324
    answer_sq = set()
    answer_three = {3} if q >= 244 and q % 3 else None
    maxerr = arb(0)
    minmargin = arb(1)
    for a in units:
        ws = [c(pow(a, -1, q)) * (a*a) / m for c in chars]
        read = sum(x*w for x, w in zip(measured, ws)).real
        exact = sum(x*w for x, w in zip(logs, ws)).real
        err = (read-exact).abs_upper()
        assert err < arb(1)/648
        if err > maxerr:
            maxerr = err
        eligible = isqrt(a)**2 != a
        if eligible or (answer_three is not None and a % 3):
            assert read < cutoff or read > cutoff
            margin = abs(read-cutoff).lower()
            assert margin > arb(1)/648
            if margin < minmargin:
                minmargin = margin
        if eligible and read > cutoff:
            answer_sq.add(a)
        if answer_three is not None and a % 3 and read > cutoff:
            answer_three.add(a)
        if q == 10 and a == 9:
            assert exact > arb(7)/8 and isqrt(a)**2 == a
            edges["old_threshold_false_positive_9"] = str(exact)
    # The independent oracle is used only after decoding the unit classes.
    truth = {a for a in units if fmpz(a).is_prime()}
    assert answer_sq == truth
    if answer_three is not None:
        assert answer_three == truth
    if q & (q-1) == 0:
        assert answer_three is not None
        primes = answer_three | {2}
        ref = {p for p in range(q) if fmpz(p).is_prime()}
        assert primes == ref
        total = 0
        for n in range(q):
            lhs = {p for p in primes if p <= n and n-p in primes}
            rhs = {p for p in ref if p <= n and n-p in ref}
            assert lhs == rhs
            total += len(lhs)
        edges.update(targets=q, primes=len(primes), ordered_pairs=total)
    return dict(q=q, samples=m, budget_fraction=str(spent), unit_primes=len(truth),
                square_test=True, mod_three_test=answer_three is not None,
                max_query_error_bound=str(maxerr), min_margin_lower_bound=str(minmargin),
                **edges)


if __name__ == "__main__":
    ctx.prec = 112
    ctx.threads = 1
    moduli = [int(x) for x in sys.argv[1:]] or [10, 30, 210, 244, 256, 512, 1024, 2310]
    print(json.dumps(dict(python_flint=flint.__version__, precision_bits=ctx.prec,
                          checks=[solve(q) for q in moduli]), indent=2))
