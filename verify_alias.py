"""Check the finite reconstruction in Aliasing.md with Arb intervals.

The arithmetic side is evaluated directly. This does not certify zeros.
Only the final discrete labels and ordered pairs are compared to trial division.
"""
from math import comb, factorial, isqrt
from itertools import product
import flint
from flint import arb, acb, ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

ctx.threads = 1


def power(n):
    base, d = n, 1
    for a in range(2, isqrt(n)+1):
        m, k = a*a, 2
        while m < n:
            m *= a
            k += 1
        if m == n and k > d:
            base, d = a, k
    return base, d


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def window(n, X, r):
    if n <= X:
        return arb(1)
    y = r*(1-3*(arb(n)/X).log())
    if y < 0:
        return arb(0)
    assert y > 0 and y < r
    flip = (2*y > r)
    if flip:
        y = r-y
    z = arb(0)
    for j in range(r+1):
        if y < j:
            break
        assert y > j
        z += (-1)**j * comb(r, j)*(y-j)**r
    z /= factorial(r)
    assert z.lower() >= 0 and z.upper() <= 1
    return 1-z if flip else z


def character(q, j, sign):
    vals = {}
    for k in range(q//4):
        a = pow(5, k, q)
        v = acb(0, arb.pi()*2*j*k/(q//4)).exp()
        vals[a], vals[q-a] = v, sign*v
    assert sorted(vals) == list(range(1,q,2))
    return vals


def check(q, L, X, exhaustive=True):
    s, ell = q.bit_length()-1, L.bit_length()-1
    assert 2**s == q and 2**ell == L and s >= 6 and 4 <= L <= q//2 and X >= 3
    K = (X+L-1)//L
    r = 2*s+16*K+16
    J = 3*K+2
    M = L*4**J
    ctx.prec = 320 + 3*r
    eta = arb(1)/(4*L*8**K*M)
    assert eta == arb(2)**(-2*ell-9*K-6)
    assert 2**16 * (3*arb(X)/2) * arb(11*K).exp() * arb(4)**(-r) < eta/16
    N = list(range(3, 3*X//2+1, 2))
    A = list(range(1,L//2,2))
    orbits = {a:[n for n in N if n%L in (a,L-a)] for a in A}
    assert sorted(sum(orbits.values(), [])) == N and max(map(len,orbits.values())) <= J
    powers = {n:power(n) for n in N}
    chi = character(q, 1, -1)
    family = []
    for j in range(L//4):
        even = character(L,j,+1)
        row = {n:chi[n%q]*even[n%L] for n in N+[1]+A}
        family.append(row)
    assert len(family) == L//4
    w = {n:window(n,X,r) * (-arb(8).log()*n/L).exp() for n in N}
    sn = {n:(arb.pi()*2*n/L).sin() for n in N+A}
    phase = {n:chi[n%q]*chi[a].conjugate() for a in A for n in orbits[a]}

    def separated(lam):
        tested = 0
        for a in A:
            ns = orbits[a]
            term = {n:phase[n]*w[n]*(1+lam*sn[n])/powers[n][1] for n in ns}
            for j,n in enumerate(ns):
                if n > X or powers[n][1] != 1:
                    continue
                rest = ns[j+1:]
                # Flip all signs to make the first nonzero digit positive.
                for values in product((-1,0,1), repeat=len(rest)):
                    v = term[n] + sum((term[b]*k for b,k in zip(rest,values) if k), acb(0))
                    if not abs(v) > eta:
                        return False, tested
                    tested += 1
        return True, tested

    if exhaustive:
        for loc in (3*M//4, 5*M//8, M//4, M//2, M):
            lam = arb(loc)/M-arb(1)/2
            ok, tested = separated(lam)
            if ok:
                break
        assert ok
    else:
        tested = 0

    # Here we provide exact arithmetic-side signals in place of zero packets.
    def measure(is_label, slope, concentrate):
        def term(n):
            a,k = powers[n]
            return arb(int(is_label(a)))/k * w[n]*(1+slope*sn[n])
        sums = [sum((row[n]*term(n) for n in N), acb(0)) for row in family]
        if concentrate:
            sums[0] += acb(eta*len(sums)/32)
        out = {}
        for a in A:
            raw = sum((row[a].conjugate()*v for row,v in zip(family,sums)), acb(0))/len(sums)
            expected = sum((phase[n]*term(n) for n in orbits[a]), acb(0))
            assert abs(raw-expected) < eta/16
            out[a] = raw
        return out

    for label in (prime, lambda a: ((a*a + 17*a + 29) % 37) < 19):
        if exhaustive:
            raw = measure(label, lam, True)
            bits = {}
            for n in N:
                if n > X:
                    break
                b,k = powers[n]
                if k > 1:
                    bits[n] = bits[b]
                    continue
                a = min(n%L, L-n%L)
                later = [m for m in orbits[a] if m > n]
                predicted = set()
                for tail in product((0,1), repeat=len(later)+1):
                    candidate = {**bits, **dict(zip([n]+later, tail))}
                    z = sum((phase[m] * w[m] * (1+lam*sn[m]) * int(candidate[m])/powers[m][1]
                             for m in orbits[a]), acb(0))
                    if abs(raw[a]-z) < eta/3:
                        predicted.add(tail[0])
                assert len(predicted) == 1
                bits[n] = predicted.pop()
            assert all(bits[n] == int(label(powers[n][0])) for n in bits)

        minus = measure(label, -arb(1)/2, False)
        plus = measure(label, arb(1)/2, True)
        seen = {}
        residual = {}
        for a in A:
            for sign in (-1,1):
                residual[sign*a] = ((plus[a]+minus[a])/2
                    + sign*(plus[a]-minus[a])/sn[a])/2
        for n in N:
            if n > X:
                break
            a = min(n%L, L-n%L)
            key = a if n%L == a else -a
            b,k = powers[n]
            if k > 1:
                seen[n] = seen[b]
            else:
                val = (residual[key]*phase[n].conjugate()).real/w[n]
                assert val < arb(1)/2 or val > arb(1)/2
                seen[n] = val > arb(1)/2
            residual[key] -= phase[n]*w[n]*int(seen[n])/k
        assert all(seen[n] == label(powers[n][0]) for n in seen)
        if label is prime:
            accepted = {2} | {n for n in seen if seen[n] and powers[n][1] == 1}
            assert accepted == {n for n in range(X+1) if prime(n)}
            for m in range(X+1):
                assert sorted(n for n in accepted if m-n in accepted) == [
                    n for n in range(m+1) if prime(n) and prime(m-n)]
    print(f"q={q} L={L} X={X} K={K} d={L//4} r={r} T={24*r} bits={2*ell+9*K+10}"
          f" max_orbit={max(map(len,orbits.values()))} sign_pairs={tested}"
          f" slope={str(float(lam)) if exhaustive else 'two-only'}")


if __name__ == "__main__":
    print("python-flint", flint.__version__)
    for args in [(64,4,9), (64,32,64), (64,16,48), (128,32,96),
                 (64,8,256,False), (256,32,256,False), (128,64,512,False)]:
        check(*args)
