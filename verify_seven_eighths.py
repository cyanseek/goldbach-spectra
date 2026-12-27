"""Interval proof of a seven-factor spectral estimate at height 7/8."""
import flint
from flint import arb as R, acb, ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
ctx.threads = 1
ctx.prec = 128
D, u, p = R("0.15"), R("0.502"), R("1.001")
T0 = R("0.8749")
T1 = R("2.60")
goal = R("1.002")
# (100 times step size, 1000 times A, raw integer multiplicity weight)
data = [(175,1100,13790), (205,1000,16235), (265,1400,14862), (295,1520,3972),
        (325,2175,9837), (355,2430,1550), (355,3037,8221)]


def parameters():
    rows = []
    mass = R(0)
    for m,n,b in data:
        h, A = R(m)/100, R(n)/1000
        C = (h*u).cosh()
        mass += b*h*(h*u).sinh()/(A+C)
        rows.append((h,A,b,C))
    alpha = (1-2*D*u)/mass
    factors = [(h,A,alpha*b,C) for h,A,b,C in rows]
    var = sum(c*h*h/(1+A if n<=2000 else 3)
              for (h,A,c,C),(_,n,_) in zip(factors,data))
    assert 0 < var < R("1.9")
    assert 2*(R("1.9")/(4*D)).exp() < 128
    assert R("1.9")/(4*D) < 4
    assert D*T1*T1 > goal
    assert goal - R("8e-5") > p
    print("python-flint",flint.__version__,"precision",ctx.prec)
    print("alpha",alpha.str(18),"variance coefficient",var.str(15))
    return factors


factors = parameters()


def loss_bound(horizontal, lo, hi):
    if horizontal:
        v, t = hi, T0
    else:
        v, t = u, lo
    bound = D*(u*u-v*v+t*t)
    for h, A, c, C in factors:
        if horizontal:
            # For C'=cosh(hv), the numerator is convex.
            w = (h*T0).cos()
            endpoints = [(h*lo).cosh(), (h*hi).cosh()]
        else:
            # On the vertical line C'=C, bound cos(ht) over the entire interval.
            w = (h*R((lo+hi)/2, (hi-lo)/2)).cos().upper()
            endpoints = [C]
        # At both endpoints the expression increases with w in [-1,1].
        vals = [A*A-1+b*b+2*A*b*w+w*w for b in endpoints]
        upper = max(val.upper() for val in vals)
        assert upper > 0
        bound -= c*(upper/(A+C)**2).log()/2
    return bound


def verify(horizontal,lo,hi,depth=0):
    bound = loss_bound(horizontal,lo,hi)
    if bound > goal:
        return 1,depth,bound.lower()
    assert depth < 22, (horizontal,lo,hi,bound)
    mid = (lo+hi)/2
    n1,d1,m1 = verify(horizontal,lo,mid,depth+1)
    n2,d2,m2 = verify(horizontal,mid,hi,depth+1)
    return n1+n2, max(d1,d2), min(m1,m2)


for axis,a,b in ((True,R(0),u),(False,T0,T1)):
    n,d,minimum = verify(axis,a,b)
    print("horizontal" if axis else "vertical", "subintervals",n,
          "max depth",d,"certified loss at least",minimum.str(14))

print("spectral and variance margins OK")


# A second check encloses each factor directly on complex boxes. It does
# not use the convexity/monotonicity reduction for the squared modulus.
ctx.prec = 224
D, u, p = R("0.15"), R("0.502"), R("1.001")
T0, T1, goal = R("0.8749"), R("2.60"), R("1.002")
factors = parameters()


def check_box(v, t, dx, horizontal, depth=0):
    span = R(dx/2, dx/2)
    z = acb(v+span, t) if horizontal else acb(v, t+span)
    loss = D*(u**2-z.real**2+z.imag**2)
    for h, A, c, C in factors:
        rr = (abs(A+(h*z).cosh())/(A+C)).upper()
        assert rr > 0
        loss -= c*rr.log()
    if loss > goal:
        return 1
    assert depth < 20, (v, t, dx, loss)
    n1 = check_box(v, t, dx/2, horizontal, depth+1)
    n2 = check_box(v + (dx/2 if horizontal else 0), t + (0 if horizontal else dx/2),
                   dx/2, horizontal, depth+1)
    return n1+n2


print("direct complex boxes, horizontal",check_box(0,T0,u,True),
      "vertical",check_box(u,T0,T1-T0,False))
