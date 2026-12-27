"""Exact checks for Energy.md. Run beside verify_rank.py with Python 3.10+.

Only integer operations and exact arithmetic on roots of unity are used.
No evaluation of L-functions or zeros. The prime-power weights below are
arbitrary small integers to isolate the character identities.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
from verify_rank import characters, collapse, units, prime_divisors


def pp(x):
    for p in prime_divisors(x):
        while x % p == 0:
            x //= p
        return x == 1
    return False


def stripped(q, x):
    while (g := gcd(q, x)) > 1:
        q //= g
    return q


@lru_cache(None)
def reduce_sum(order, angles):
    return collapse(Counter(angles), order)


def run():
    counts = Counter()
    for n in range(6, 130, 2):
        u = units(2*n)
        order = len(u)
        rows = [c for c in characters(2*n) if c[2*n-1] == order//2]
        labels = [x for x in range(1, n) if 3*n < 8*x < 5*n]
        central = [x for x in labels if gcd(x, n) == 1]
        extra = [1] + [x for x in labels if gcd(x, n) > 1 and pp(x)]
        all_x = central + extra

        @lru_cache(None)
        def kernel(d):
            return [x for x in u if (x-1) % d == 0]

        @lru_cache(None)
        def rep(d, x):
            return next(a for a in u if (a-x) % d == 0)

        # Evaluate chi* on a nonunit exactly by removing principal local factors.
        def extend(c, x):
            d = stripped(2*n, x)
            if any(c[t] for t in kernel(d)):
                return None
            return c[rep(d,x)]

        vals = [{x:extend(c,x) for x in all_x} for c in rows]

        def actual(block, x, y):
            a = [vals[i] for i in block]
            return reduce_sum(order, tuple(sorted((c[y]-c[x]) % order for c in a
                                                if c[x] is not None and c[y] is not None)))

        for q in [1,2,3,4,6,8]:
            if n % q:
                continue
            m = n//q
            if m <= 2 or (q > 4 and m % 2 == 0):
                continue
            groups = defaultdict(list)
            for i,c in enumerate(rows):
                groups[tuple(c[t] for t in kernel(m))].append(i)
            for block in groups.values():
                weight = len(block)
                assert 2*weight == len(units(m))
                c = rows[block[0]]
                sign = 1 if c[n+1] == order//2 else -1
                counts['blocks'] += 1
                for x in central:
                    for y in central:
                        value = weight*((x == y)+sign*(x+y == n))
                        assert actual(block,x,y) == ({0:value} if value else {})
                        counts['gram'] += 1
                for x in extra:
                    for y in all_x:
                        d, e = stripped(2*n, x*y), stripped(m, x*y)
                        part = [i for i in block if all(rows[i][a] == 0 for a in kernel(d))]
                        predicted = {}
                        if part and ((x-y) % e == 0 or (x+y) % e == 0):
                            c0 = rows[part[0]]
                            phase = (c0[rep(d,y)] - c0[rep(d,x)]) % order
                            predicted = collapse({phase:len(part)},order)
                        assert actual(block,x,y) == predicted
                        counts['boundary'] += 1
                if q == 1 or (q == 3 and m >= 8):
                    assert all(not actual(block,1,x) for x in central)
                if q == 4 and n % 8 == 0:
                    left,right = n//2-1,n//2+1
                    if sign == 1:
                        assert c[left] == c[right]
                        assert 2*c[right] % order == order//2
                    else:
                        assert (c[left]-c[right]) % order == order//2
        if n >= 16 and n & (n-1) == 0:
            lower = [i for i,c in enumerate(rows) if c[n+1] == 0]
            g = n//4+1
            pos = [i for i in lower if rows[i][g] == order//4]
            neg = [i for i in lower if rows[i][g] == 3*order//4]
            assert len(pos)*8 == len(units(n)) and len(pos) == len(neg)
            assert {tuple((-rows[i][x]) % order for x in u) for i in pos} == {
                tuple(rows[i][x] for x in u) for i in neg}
            assert all(rows[i][n//2+1] == order//2 for i in pos+neg)
            assert all(all(vals[i][x] is None for x in extra if x != 1) for i in lower)
            a = {x:2+(7*x+n)%11 for x in central}
            a[1] = 5
            D = sum(a[x]**2 for x in central)
            G = sum(a[x]*a[n-x] for x in central)
            for block in [pos,neg]:
                for x in central:
                    e = (x == n//2-1) - (x == n//2+1)
                    assert actual(block,1,x) == ({0:e*len(block)} if e else {})
                terms = Counter()
                for i in block:
                    for x in a:
                        for y in a:
                            terms[(rows[i][y]-rows[i][x]) % order] += a[x]*a[y]
                b = a[n//2-1]-a[n//2+1]
                assert collapse(terms,order) == {0:len(block)*(D-G+a[1]**2+2*a[1]*b)}
                counts['dyadic'] += 1
        reduce_sum.cache_clear()
    assert pow(3,2,8) == 1 and pow(7,2,24) == 1
    assert 3*130 < 8*53 < 8*79 < 5*130 and (79-53) == 130//5
    assert any(c[25] == 6 and c[79 % 26] == c[53 % 26] for c in characters(26))
    print("Even N from 6 through 128.", dict(counts))
    print("N=8,24: no i-sector. N=130: q=5 aliases the two prime labels 53,79.")
    print("OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
