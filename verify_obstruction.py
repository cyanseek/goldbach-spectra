"""Finite ball checks of the indistinguishability witness. No downloads."""
from flint import ctx, arb, acb
import flint

if not __debug__:
    raise SystemExit("Assertions are required.")

ctx.prec = 160
ctx.threads = 1


def block_support(s, d):
    N, D, L = 1 << s, 1 << d, s//d
    S = {a for a in range(N) if any((a >> (d*i)) % D == 0 for i in range(L))}
    assert len(S) == N-(D-1)**L*(1 << (s-L*d)) and len(S)*D <= L*N
    return S


def translate(pattern, d):
    a = 0
    for j,t in enumerate(pattern):
        shift = d*j
        digit = (-((a+t) >> shift)) % (1 << d)
        a += digit << shift
    return a


def witness(s, d, M, pad=False):
    N, L = 1 << s, s//d
    S = block_support(s, d)
    if pad:
        assert (1 << d) >= s*s and (1 << (d-1)) < s*s
        k = int((arb(N)/arb(N).log()).floor().unique_fmpz())
        assert len(S) <= k
        for b in range(N):
            if len(S) == k:
                break
            S.add(b)
    assert len(S) <= M < N
    # Omega = {0,...,M-1}. The Dirichlet kernel computes P in O(N L).
    phase = [acb(0,-2*arb.pi()*t/N).exp() for t in range(N)]
    kernel = [acb(M)] + [(1-phase[M*t%N])/(1-phase[t]) for t in range(1,N)]
    p, P, budget = {0:acb(1)}, kernel[:], arb(M)
    threshold = arb(M)/arb(L).sqrt()
    while True:
        candidates = [t for t in range(1,N) if t not in p and abs(P[t]) > threshold]
        if not candidates:
            break
        b = max(candidates, key=lambda t:float(abs(P[t])))
        p[b] = -P[b]/M
        budget -= abs(P[b])**2/M
        P = [v+p[b]*kernel[(t-b)%N] for t,v in enumerate(P)]
        assert len(p) <= L and budget > 0
    assert all(t in p or abs(v) < threshold for t,v in enumerate(P))
    assert abs(P[0]) < M or P[0] == M
    a = translate(p,d)
    assert all((a+t)%N in S for t in p)
    y = [p.get((t-a)%N,acb(0))-P[(t-a)%N]/N for t in range(N)]
    scale = N*arb(L).sqrt()/M
    assert all(t in S or abs(v)*scale < 1 for t,v in enumerate(y))
    target = (N-M)*arb(L).sqrt()/M
    assert abs(y[a])*scale > target or (P[0] == M and p[0] == 1)
    # A radix-two FFT in ball arithmetic tests every measured frequency.
    # The smaller example also gets a separate quadratic-time verification.
    def fft(a):
        if len(a) == 1:
            return a
        left, right = fft(a[::2]), fft(a[1::2])
        step = N//len(a)
        weights = [z*phase[-(j*step)%N] for j,z in enumerate(right)]
        return ([z+w for z,w in zip(left,weights)]
                + [z-w for z,w in zip(left,weights)])
    assert all(abs(v) < arb(2)**-90 for v in fft(y)[:M])
    if N <= 1024:
        for j in range(M):
            measured = sum((v*phase[-(j*t)%N] for t,v in enumerate(y)), acb(0))
            assert abs(measured) < arb(2)**-108
    print("N",N,"k",len(S),"M",M,"L",L,"U",sorted(p),"shift",a,
          "lower",float(target),"witness",float(abs(y[a])*scale),
          "frequencies verified by Arb FFT",M)


if __name__ == "__main__":
    print("python-flint",flint.__version__,"precision",ctx.prec)
    witness(10,3,360)
    witness(12,3,1920)
    witness(16,8,8192,True)
