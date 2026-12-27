"""Exact finite checks for Contact.md. Standard-library Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, gcd, isqrt, lcm, prod


def sieve(n):
    table = bytearray(b'\x01')*(n+1)
    table[0] = table[1] = 0
    for p in range(2,isqrt(n)+1):
        if table[p]:
            table[p*p::p] = bytes((n-p*p)//p+1)
    return table


def valuations():
    table = sieve(2000)
    counts = [0,0,0,0]
    for n in range(8,2001,2):
        s = [x for x in range(1,n) if table[x] and table[n-x]]
        for i,(q,phi) in enumerate(((2,1),(3,2),(4,2))):
            if n%q == 0:
                both = [x for x in s if (x-1)%q == (n-x+1)%q == 0]
                assert phi*len(both) == len(s)
                counts[i] += 1
        for p in range(2,isqrt(n-2)+1):
            if n%(p*p) == 2:
                for x in range(1,n):
                    assert ((x*(n-x)-1)%(p*p)==0) == ((x-1)%p==0)
                    counts[3] += 1
    print('Exact tests at moduli 2,3,4 and branch entries',counts)


def local(n,p):
    q = p*p
    bad = total = 0
    for x in range(q):
        y = n-x
        if x%p==0 or y%p==0:
            continue
        total += 1
        if ((x-1)%q==0 or (y-1)%q==0 or
            (p>=5 and (x*y-1)%q==0) or
            (p>=7 and (x*x-1)*(y*y-1)%p==0)):
            bad += 1
    assert total == p*(p-(2 if n%p else 1))
    return Q(bad,total)


def local_checks():
    maxima = {}
    for p in [3,5,7,11,13,17,19,23,29,31]:
        m = max(local(n,p) for n in range(p*p))
        bound = {3:Q(2,3),5:Q(7,15)}.get(p,Q(4*p+2,p*(p-2)))
        assert m <= bound <= Q(6,7)
        maxima[p] = str(m)
    print('Maximum local bad fractions over all target classes',maxima)
    for n in range(0,72,2):
        a = [x for x in range(72) if gcd(x*(n-x),72)==1]
        A = {x for x in a if (x-1)%8==0}
        B = {x for x in a if (n-x-1)%9==0}
        assert len(a)*len(A & B) == len(A)*len(B)
    print('Independent model covariance: all 36 even target classes modulo 72')


def norm_checks():
    reps = {}
    for m,x,y in product(range(1,33),range(50),range(1,51)):
        n = x*x+m*y*y
        g = gcd(x,y)
        u,v,w = x//g,y//g,n//(g*g)
        assert gcd(v,w)==1
        a = (u*pow(v,-1,w))%w
        assert (a*a+m)%w==0
        key = (m,n,g,a)
        assert key not in reps
        reps[key] = x,y
    print('Primitive residue keys including gcd',len(reps))


def trunc(n,k):
    return sum((-1)**j*comb(n,j) for j in range(k+1))


def sieve_checks():
    t = 0
    for ns in product(range(9),repeat=3):
        for ks in [(0,1,2),(1,2,3),(2,3,4)]:
            u = [trunc(n,2*k) for n,k in zip(ns,ks)]
            v = [trunc(n,2*k+1) for n,k in zip(ns,ks)]
            loss = sum((u[j]-v[j])*prod(u[:j]+u[j+1:]) for j in range(3))
            assert prod(u)-loss <= int(not any(ns)) <= prod(u)
            t += 1
    print('Grouped sieve bounds',t)


def witness():
    x,y = 2400021083,2400001403
    n = x+y
    # 10 < log(n) < 23. Use e < 3, and a partial exp(23) series.
    assert 3**10 < n < sum(Q(23**i,factorial(i)) for i in range(46))
    def prime(a):
        return a >= 2 and all(a%d for d in range(2,isqrt(a)+1))
    for a,b in [(x,y),(y,x)]:
        assert prime(a) and n<=3*a<=2*n and a%4==3
        u = (a+1)//12
        assert a+1==12*u and a-1==2*(6*u-1)
        assert prime(u) and prime(6*u-1) and u > 23**6
        assert 30%gcd(a-1,n)==0 and n*n <= 10*lcm(a-1,b+1)
    large = [67,977,172279,2364673]
    assert prod(large)*2**3*3**3 == x*y-1
    assert len(set(large))==len(large) and all(prime(p) for p in large)
    print('Both orientations pass all five tests:',n,'=',x,'+',y)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    valuations()
    local_checks()
    norm_checks()
    sieve_checks()
    witness()
    print('OK')
