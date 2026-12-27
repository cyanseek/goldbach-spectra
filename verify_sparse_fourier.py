"""Finite Arb checks for SparseFourier.md and SparseGaussian.md.

The sampling tests use prescribed complex amplitudes and errors. They do
not evaluate arithmetic zero packets. All slope choices are deterministic.
"""
from functools import lru_cache
from math import isqrt
import flint
from flint import arb, acb, arb_mat, ctx

if not __debug__:
    raise SystemExit("Assertions are required.")

ctx.prec = 320
ctx.threads = 1


def matrix(n, m, entry):
    return arb_mat(n, m, [entry(i,j) for i in range(n) for j in range(m)])


def select(A, rows=None, cols=None):
    if rows is None:
        rows = range(A.nrows())
    if cols is None:
        cols = range(A.ncols())
    return matrix(len(rows), len(cols), lambda i,j: A[rows[i], cols[j]])


def row_abs(A, i):
    return sum((abs(A[i,j]) for j in range(A.ncols())), arb(0))


def absolute(A):
    return matrix(A.nrows(), A.ncols(), lambda i,j: abs(A[i,j]))


@lru_cache(maxsize=200000)
def kernel(N, m, u, d):
    assert u % 2 and N % m == 0
    if d % N == 0:
        return arb(1)
    v = arb((d*u) % N)/N
    return ((m*v).sin_pi()/(m*v.sin_pi()))**2


def test_kernel():
    N, m, u = 32, 8, 3
    y = [acb(j-7, j*j-4) for j in range(N)]

    def phase(j):
        return acb(0, 2*arb.pi()*(j%N)/N).exp()

    coeffs = {j:sum(y[b]*phase(j*b) for b in range(N))
              for j in range(-u*(m-1), u*m, u)}
    for a in range(N):
        measured = sum((m-abs(i))*phase(-u*i*a)*coeffs[u*i]
                       for i in range(1-m, m))/(m*m)
        direct = sum(kernel(N,m,u,b-a)*y[b] for b in range(N))
        assert abs(direct-measured) < arb(2)**-240
        assert sum(kernel(N,m,u,b-a) for b in range(N)).contains(N//m)
    for j in range(6):
        m = 1 << j
        for d in range(1,N):
            mean = sum(kernel(N,m,u,d) for u in range(1,N,2))/(N//2)
            assert mean < arb(2)/m or mean.contains(arb(2)/m)
    print("Full Fourier-to-kernel identity and all dyadic averaging cases at N=32 passed.")


def design(N, S):
    k, ell = len(S), len(S).bit_length()
    assert len(set(S)) == k and S[0] == 0
    # The signal has arbitrary amplitudes of both signs. Ambient error is
    # (1+i)/2 everywhere and additional packet error is (1-i)/2 everywhere.
    z = matrix(k, 2, lambda i,j: (-1)**(i+j)*2**(90-10*j)*(i*i+3*j+2))
    p = arb_mat(k, 2)
    V = matrix(k, k, lambda i,j: int(i==j))
    h = matrix(k, 1, lambda i,j: 1)
    T = list(range(k))
    row_budget = 0

    for t in range(ell):
        n = len(T)
        if not n:
            break
        request = max((512*k+2**t-1)//2**t, (k+ell-1)//ell)
        m = 1 << (request-1).bit_length()
        assert m < N
        row_budget += 2*m
        w = [sum(abs(V[i,j]) for i in range(k)) for j in range(n)]
        D, H = sum(w), N-k+sum(h[i,0] for i in range(k))
        assert (t == 0 or D < arb(k)/4**t) and H < 2*N
        B = 64*H/m
        # First try a slope near a Fejer zero, then a fixed sequence of units.
        proposals = [1, (N//m)|1] + [((j*1234567+331) % N)|1 for j in range(512)]
        for u in proposals:
            K = matrix(n,k,lambda i,j:kernel(N,m,u,S[j]-S[T[i]]))
            A = K*V
            r = [sum(abs(A[i,j]-int(i==j)) for j in range(n)) for i in range(n)]
            b = matrix(n,1,lambda i,j:1+N//m+sum(
                K[i,a]*(h[a,0]-1) for a in range(k)))
            if (sum(w[i]*r[i] for i in range(n)) < 8*D**2/m and
                    sum(w[i]*b[i,0] for i in range(n)) < 8*D*H/m):
                break
        else:
            raise AssertionError("No witness in this short list.")
        good = [i for i in range(n) if r[i] < arb(1)/4 and b[i,0] < B]
        G = good
        J = [i for i in range(n) if i not in G]
        assert sum(w[i] for i in J) < 32*D**2/m+D/8
        P = select(A,G,G).inv()
        C = P*select(A,G,J)
        assert all(row_abs(P,i) < arb(4)/3 for i in range(len(G)))
        assert all(row_abs(C,i) < arb(1)/3 for i in range(len(G)))

        # Transform the prescribed ambient and packet errors analytically.
        noise = matrix(n, 2, lambda i,j:(N//m+(-1)**j*K[i,0])/2)
        vg = select(V,cols=G)
        p = p + vg*P*select(K*(z-p)+noise,G)
        V = select(V,cols=J)-vg*C
        h = h+absolute(vg)*absolute(P)*select(b,G)
        T = [T[j] for j in J]
        if T:
            assert sum(row_abs(V,i) for i in range(k)) < D/4
        assert N-k+sum(h[i,0] for i in range(k)) < 2*N
        print(f"t={t} remaining={n} m={m} slope={u} eliminated={len(G)}")
    assert not T and row_budget <= 4100*k and row_budget < N
    bound = 2+256*arb(N)/k*ell
    errors = [abs(acb(p[i,0]-z[i,0],p[i,1]-z[i,1])) for i in range(k)]
    assert all(errors[i] < h[i,0]+1 and h[i,0]+1 < bound for i in range(k))
    print(f"N={N} k={k} row_upper={row_budget} gain_upper={float(bound):.4g}"
          f" observed_error_upper={int(max(float(e.upper()) for e in errors))+1}")



def check_projection():
    q = 256
    m, L, N = q//4, q//2, q//8
    exps = {}
    for v in range(2*N):
        a = pow(5, v, q)
        exps[a], exps[q-a] = (1,v),(-1,v)
    assert sorted(exps) == list(range(1,q,2))
    eps = {1:1,q-1:-1,L+1:-1,L-1:1}
    phase = [acb(0,arb.pi()*i/N).exp() for i in range(2*N)]

    def character(j,a):
        sign,v = exps[a % q]
        return sign*phase[(v*(1+2*j))%(2*N)]

    A = list(range(1,m,2))
    assert sorted(exps[a][1] % N for a in A) == list(range(N))
    indices = list(range(3,7*m,2))
    weights = {n:arb(n%17-8) for n in indices}
    weights[1] = arb(0)
    common = acb(23,-7)
    z, tail = {}, {}
    self_count = 0
    for a in A:
        b = pow(a,-1,L)
        b = min(b,L-b)
        e = eps[(a*b)%q]
        da = weights[a] + e*weights[b]/b
        db = weights[b] + e*weights[a]/a
        if a != 1:
            self_count += int(a == b)
            recovered = (da-e*db/b)*a*b/(a*b-1)
            assert abs(recovered-weights[a]) < arb(2)**-240
        z[a] = character(0,a)*da - (common if a == 1 else 0)
        rest = arb(0)
        for n in indices:
            if n < m:
                continue
            direct = (n * pow(a,-1,q)) % q
            inverse = (n*a) % q
            rest += eps.get(direct,0)*weights[n]+eps.get(inverse,0)*weights[n]/n
        tail[a] = character(0,a)*rest
    assert self_count > 0
    for j in range(N):
        direct = sum(weights[n]*(character(j,n)+character(j,n).conjugate()/n)
                     for n in indices)-common
        packed = sum((z[a]+tail[a])*phase[(2*j*exps[a][1])%(2*N)] for a in A)
        assert abs(direct-packed) < arb(2)**-240
    print("Signed orbit projection, inverse rows and offset passed with q=256.")

def check_constants():
    x = arb(256)
    log2 = arb(2).log()
    assert 398*log2 > x
    assert arb(1)/8+2+2*arb(2).sqrt() < 5
    assert 32*x*(-x).exp()/(1-(-x).exp())**2 < 1
    assert (1+(-x).exp())*arb(7)/5 < 2
    assert 2+256*x*(2*x) < 513*x**2
    assert 2 < (x*log2).sqrt()
    assert (512*x).log() < (x*log2).sqrt()
    assert (x*log2).sqrt() > 2
    err = arb(6156)/512**2
    assert err < arb(1)/32
    print("Relative error throughout the stated range", err)
    assert 4*(512*2+1) == 4100
    assert (arb(2)/32).exp() < 2
    assert arb(8)/512+arb(4)/3*64*8/512**2 < arb(1)/32
    assert arb(1)/8+arb(40)/512 < arb(1)/4


def check_cover():
    for s in (8,10,14,16,18):
        q, m = 1 << s, 1 << (s-2)
        D = isqrt(isqrt(isqrt(m)))
        powers = set()
        for root in range(2,isqrt(m)+1):
            n = root**2
            while n < m:
                powers.add(n)
                n *= root
        cover = {a for a in range(1,m,2)
                 if a <= D or a in powers or all(a%d for d in range(2,D+1))}
        # This list is used only after fixing the cover.
        primes = [a for a in range(3,m,2) if all(a%d for d in range(2,isqrt(a)+1))]
        for p in primes:
            n = p
            while n < m:
                assert n in cover
                n *= p
        full = set(cover)
        for a in cover:
            b = pow(a,-1,2*m)
            full.add(min(b,2*m-b))
        for a in full:
            b = pow(a,-1,2*m)
            assert min(b,2*m-b) in full
        print(f"q={q} presieve={D} cover_closed={len(full)} coordinates={m//2}")


if __name__ == "__main__":
    print("python-flint",flint.__version__,"precision",ctx.prec)
    check_constants()
    test_kernel()
    check_projection()
    design(1<<22,[0,70]+[i*128 for i in range(5,67)])
    design(1<<24,sorted({0,1,2,3} | {(j*70657)**2 % (1<<24) for j in range(1,33)}))
    check_cover()
