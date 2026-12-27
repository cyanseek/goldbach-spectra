"""Finite checks accompanying LogPeriod.md. No L-function zero data are used."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod

from flint import arb, arb_poly, ctx

if not __debug__:
    raise SystemExit('Run with assertions enabled.')
ctx.threads = 1
ctx.prec = 1536


def constants():
    c = arb("1e-14")
    lam1, lam2 = arb("6e-5"), arb("2e-5")
    assert arb("0.95") - lam1 - lam2 - arb("1e-5") > arb("0.9499")
    assert arb("1.01") - lam1 - lam2 > arb("1.005")
    assert 2 * 120**2 * c < lam2**2
    assert 240 * c.sqrt() * arb(7).log() < lam1
    assert 2 * (arb("0.67") * arb("2.5")**2 / arb("1.2")).exp() < 128
    beta = arb("0.499")
    assert (beta - 1).exp() / beta < 2
    u = arb("1.005") - beta
    h = arb("2.5")
    c0 = (1 - arb("0.6") * u) * (2 + (h*u).cosh()) / (h*(h*u).sinh())
    assert c0 < arb("0.669")
    assert F(4096, 30**4) < F(1, 168)
    assert F(1, 168) + F(2, 1000) < F(1, 84)
    print("ball and rational margins OK, c0 =", c0.str(15))
    print("coefficient exponent margin =", (lam1 - 240*c.sqrt()*arb(7).log()).str(15))


def factors(n):
    out = []
    for p in range(2, n+1):
        if p*p > n:
            break
        while n % p == 0:
            out.append(p)
            n //= p
    if n > 1:
        out.append(n)
    return out


def selberg(cut, ell):
    fac = {d: factors(d) for d in range(1, cut+1)}
    D = [d for d, ps in fac.items() if len(ps) == len(set(ps)) and gcd(d, 2*ell) == 1]
    mu = {d: (-1)**len(fac[d]) for d in D}
    V = {d: F(prod(p-2 for p in fac[d]), 2**len(fac[d])) for d in D}
    kappa = {d: F(2**len(fac[d]), d) for d in D}
    G = sum(1/V[d] for d in D)
    y = {d: mu[d]/(V[d]*G) for d in D}
    lam = {d: sum(mu[v//d]*y[v] for v in D if v%d == 0)/kappa[d] for d in D}
    assert lam[1] == 1 and all(abs(lam[d]) <= d for d in D)
    quad = sum(lam[d]*lam[e]*kappa[d]*kappa[e]/kappa[gcd(d,e)] for d in D for e in D)
    assert quad == 1/G
    for v in D:
        assert sum(kappa[d]*lam[d] for d in D if d%v == 0) == y[v]
    if cut <= 17:
        for m in {lcm(d, e) for d in D for e in D}:
            assert sum((n*(n+ell*32))%m == 0 for n in range(m)) == 2**len(factors(m))
    return G


def sieve_checks():
    shifts = [1, 2, 3, 5, 9, 15, 21, 35, 105]
    for cut in (17, 37, 71):
        G1 = selberg(cut, 1)
        for ell in shifts:
            xi = prod(F(p, p-2) for p in set(factors(ell)) if p > 2)
            assert G1 <= xi * selberg(cut, ell)
    print("two-class sieve OK, 27 cutoff/shift pairs")


def order(K, gap):
    m = 1
    if gap:
        while m*m*gap < 900*K:
            m *= 2
    return m


def orbit(a, L):
    b = pow(a, -1, L)
    return tuple(sorted({a, L-a, b, L-b}))


def gap_billing(q, K, extra_cut=None):
    L, N, X = q//2, q//8, q*K
    Z = 2*X
    x = arb(Z).log()
    cut = isqrt(isqrt(isqrt(Z)))
    mode = 'prescribed'
    if extra_cut is not None:
        mode, cut = 'auxiliary', extra_cut
    rows = defaultdict(list)
    for n in range(3, Z, 2):
        if all(n%d for d in range(2, cut+1)):
            rows[n%L].append(n)
    T = sum(map(len, rows.values()))
    pairs = Counter()
    for row in rows.values():
        for i, n in enumerate(row):
            for v in row[i+1:]:
                pairs[(v-n)//L] += 1
    assert sum(len(row)**2 for row in rows.values()) == T + 2*sum(pairs.values())
    orbits = {orbit(a,L) for a in rows}
    orders = {}
    for O in orbits:
        gap = min(((v-u)//L for a in O for u, v in zip(rows[a], rows[a][1:])), default=0)
        orders[O] = order(K,gap)
    M = order(K,1)
    charge = sum(orders.values())
    assert charge <= T + 60*arb(K).sqrt()*sum(v/arb(h).sqrt() for h, v in pairs.items())
    bill = 0
    m = 1
    while m <= M:
        support = {min(a,L-a) for O in orbits if orders[O] >= m for a in O}
        padded = max(len(support), int((N/x).ceil().unique_fmpz()))
        bill += m*padded
        m *= 2
    assert bill <= 8*charge + 2*M*(1+N/x)
    print(f"{mode} mask q={q} K={K} D0={cut} candidates={T} pairs={sum(pairs.values())} "
          f"orbits={len(orbits)} sum_m={charge} sum_mk={bill} orders={sorted(set(orders.values()))}")


def kernel(u, m):
    H = u if u > 1 else arb(1)
    y = arb_poly([1-2*u/H, 2/H])
    a, b = arb_poly([1]), y
    P = arb_poly([m])
    for j in range(1,m):
        P += (2*(m-j))*b
        a, b = b, 2*y*b-a
    Q = (P*(arb(1)/(m*m)))**2
    assert Q.degree() <= 2*m - 2
    assert abs(Q(u) - 1) < arb("1e-50")
    assert sum(map(abs,Q.coeffs())) < 7**(2*m)
    return Q


def synthetic_rows(K, self_inverse):
    # A normalized real model n/L = shift + j uses exact adjacent gaps.
    # These are artificial rows, not a sequence of zeros or prime data.
    x = arb("1e16")
    m = order(K,1)
    digits = [arb(0)] + [arb(1)/d for d in range(1,8)]
    rows = [[] for _ in range(1 if self_inverse else 2)]
    points = []
    for a, row in enumerate(rows):
        shift = arb(1+2*a)/4
        for j in range(4*K):
            u = (arb(4*K)/(shift+j)).log()
            digit = (3*j+2*a+6)%8
            sign = (-1)**j
            row.append((u, sign, digit))
            points.append((4*j+1+2*a, a, j))
    points.sort()
    eps = 1 if self_inverse else -1
    err = arb("1e-12")/7**(2*m)
    for _, a, j in points:
        u, sign, digit = rows[a][j]
        b = 0 if self_inverse else 1-a
        Q = kernel(u,m)
        A = [err*(-1)**r for r in range(2*m)]
        direct = reflected = arb(0)
        for h, row_id in enumerate((a,b)):
            for v, theta, d in rows[row_id]:
                if v is None:
                    continue
                assert v <= u or v is u
                arg = v if h == 0 else 2*x-v
                amp = theta*digits[d]
                if h:
                    amp *= eps*((v-x)/500).exp()
                    reflected += abs(amp*Q(arg))
                elif v is not u:
                    direct += abs(amp*Q(arg))
                for r in range(2*m):
                    A[r] += amp
                    amp *= arg
        assert direct < arb(1)/168
        assert reflected < arb("1e-3")
        recovered = sign*sum(c*z for c,z in zip(Q.coeffs(),A))
        close = [i for i,y in enumerate(digits) if abs(recovered-y) < arb(1)/84]
        assert close == [digit]
        rows[a][j] = (None, sign, digit)
    print(f"synthetic shifted rows K={K} self_inverse={self_inverse} "
          f"m={m} sequential digits={len(points)} OK")


if __name__ == "__main__":
    constants()
    sieve_checks()
    for params in ((1024,1), (4096,3), (8192,9), (262144,1)):
        gap_billing(*params)
    gap_billing(16384,1,23)
    for params in ((1,True), (2,False), (5,True)):
        synthetic_rows(*params)
