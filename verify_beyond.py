"""Check BeyondPeriod.md with an exact cover and Arb bounds.

The finite model uses directly constructed amplitudes and synthetic errors.
No zeros of large conductors are evaluated. Run with python-flint 0.9.0.
"""
from math import isqrt
import flint
from flint import arb, acb, arb_mat, ctx

if not __debug__:
    raise SystemExit("Assertions are required.")

ctx.prec = 512
ctx.threads = 1


def strip():
    D, h, u = arb(3)/10, arb(5)/2, arb(253)/500
    C = (h*u).cosh()
    c = (1-2*D*u)*(2+C)/(h*(h*u).sinh())
    for a,b,bound in [(9499,15000,1011),(15000,17000,1173),(17000,18500,1180)]:
        left,right = arb(a)/10000,arb(b)/10000
        for end in (left,right):
            w = (h*end).cos()
            for cp in (arb(1),C):
                ratio = (3+4*cp*w+cp**2+w**2).sqrt()/(2+C)
                assert 0 < ratio < 1
                assert D*left**2-c*ratio.log() > arb(bound)/1000
    assert D*(arb(19499)/10000)**2 > arb(111)/100
    assert arb(1)/100000+arb(201)/200 < arb(101)/100
    assert 40000*arb(1)/10**12 < arb(1)/200000
    print("Twelve corners, next strip, spectral margin and stage exponent passed.")


def blocks(q, K, d0):
    L, Z = q//2, 2*K*q
    rows = {a:[] for a in range(1,L,2)}
    for n in range(3,Z,2):
        if not any(n % p == 0 for p in range(2,d0+1)):
            rows[n%L].append(n)
    groups, seen = [], set()
    for a in rows:
        if a in seen:
            continue
        b = pow(a,-1,L)
        group = {a,b,L-a,L-b}
        seen.update(group)
        groups.append((max(len(rows[r]) for r in group),group))
    assert seen == set(rows)
    return groups, rows


def cost(q,K):
    Z, N = 2*K*q, q//8
    D = isqrt(isqrt(isqrt(Z)))
    groups, rows = blocks(q,K,D)
    J = max(len(row) for row in rows.values())
    total = sum(map(len,rows.values()))
    assert J <= 4*K and J*arb(2*K).log() <= 150*K
    pad = int((arb(N)/arb(Z).log()).ceil().unique_fmpz())
    d, bill = 1, 0
    while d < 2*J:
        k = sum(len(g)//2 for t,g in groups if t*2>d)
        bill += d*max(k,pad)
        d *= 2
    assert bill <= 8*total+4*J*pad
    print(f"q={q} K={K} sieve={D} unknown={total} peak={J} stage_sum={bill}")


def mass(n):
    """For the direct finite model only. This is the ground truth."""
    for p in range(2,isqrt(n)+1):
        if n % p:
            continue
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        return arb(1)/k if n == 1 else arb(0)
    return arb(1)


def check(q,K,cut):
    """Use all frequencies. The separate sampling script tests thinning."""
    N,L,Z = q//8,q//2,2*K*q
    groups, rows = blocks(q,K,cut)
    # Vary the cutoff to test unequal orbit sizes, independent of Section 5.
    terms = sorted(n for row in rows.values() for n in row)
    J = max(map(len,rows.values()))
    pos = {n: arb(n).log()/arb(Z).log() for n in terms}
    inv = {n:(-arb(n).log()/500).exp() for n in terms}
    amps = {n:mass(n)*(1+arb(n)/Z) for n in terms}
    for row in rows.values():
        assert all(pos[v]-pos[u] > 1/(4*K*arb(Z).log()) for u,v in zip(row,row[1:]))
    exps = {}
    for i in range(2*N):
        r = pow(5,i,q)
        exps[r], exps[q-r] = (0,i),(1,i)
    assert set(exps) == set(range(1,q,2))
    phases = [acb(0,arb.pi()*r/N).exp() for r in range(2*N)]

    def chi(nu,h,n):
        neg,i = exps[n%q]
        return (-1)**(nu*neg)*phases[((2*h+1)*i)%(2*N)]

    def atom(nu,h,j,n):
        z = chi(nu,h,n)
        return (z+z.conjugate()*inv[n]*(-1)**j)*pos[n]**j

    def epsilon(a,b):
        assert (a*b)%q in [1,L+1]
        return 1 if a*b % q == 1 else -1

    def mult(a,j,n):
        b = pow(a,-1,L)
        m = int(n%L==a)+int(n%L==b)*epsilon(a,b)*inv[n]*(-1)**j
        return (-1)**(n//L)*pos[n]**j*m

    previous = {}
    solves = 0
    d = 1
    while d < 2*J:
        recovered = {}
        for j in range(d):
            parity = {}
            for nu in [0,1]:
                wave = []
                for h in range(N):
                    packet = sum((atom(nu,h,j,n)*amps[n] for n in terms),acb(0))
                    prediction = sum((atom(nu,h,j,n)*v for n,v in previous.items()),acb(0))
                    noise = acb((-1)**h,(-1)**(nu+j))/2**280
                    wave.append(packet+noise-prediction)
                for a in range(1,L//2,2):
                    val = sum((chi(nu,h,a).conjugate()*w for h,w in enumerate(wave)),acb(0))/N
                    parity[a,nu] = val.real
            for a in range(1,L//2,2):
                recovered[a,j] = (parity[a,1]+parity[a,0])/2
                recovered[L-a,j] = (parity[a,1]-parity[a,0])/2
                for b in (a,L-a):
                    model = sum((mult(b,j,n)*(amps[n]-previous.get(n,0)) for n in terms),arb(0))
                    assert abs(recovered[b,j]-model) < arb(1)/2**240
        for t,group in groups:
            if not (d<2*t and t<=d):
                continue
            cols = sorted(n for a in group for n in rows[a])
            rs = [(a,j) for a in sorted(group) for j in range(len(rows[a]))]
            assert 0 < len(cols) == len(rs)
            size = len(cols)
            mat = arb_mat(size,size,[mult(a,j,n) for a,j in rs for n in cols])
            values = arb_mat(size,1,[recovered[e] for e in rs])
            hat = mat.inv()*values
            for i,n in enumerate(cols):
                assert abs(hat[i,0]-amps[n]) < arb(1)/2**128
                previous[n] = hat[i,0]
                assert (hat[i,0] > (1+arb(n)/Z)*3/4) == (amps[n] > (1+arb(n)/Z)*3/4)
            solves += 1
        d *= 2
    assert sorted(previous) == terms
    print(f"q={q} K={K} filter={cut} direct positions={len(terms)} peak={J} orbit solves={solves}")


if __name__ == "__main__":
    print("python-flint",flint.__version__,"precision",ctx.prec)
    strip()
    for c in [(64,1,1),(64,3,7),(128,2,5),(256,3,11)]:
        check(*c)
    for q,K in [(64,1),(256,3),(4096,4),(65536,8)]:
        cost(q,K)
