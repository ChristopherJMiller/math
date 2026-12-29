"""Finite, exact checks for Smith forms and Frobenius lifts for cyclotomic jets."""
from itertools import combinations
from math import comb, factorial, prod
from fractions import Fraction
from functools import cache


def vp(a, p):
    if a == 0:
        return float('inf')
    n = 0
    while a % p == 0:
        a //= p
        n += 1
    return n


def block(p, length, b):
    length, b = sorted((length, b))
    sums = [0]
    for k in range(1, length+1):
        weights = [vp(comb(b+k-1, i), p)-i for i in range(length)]

        def energy(rows):
            return sum(weights[i] for i in rows) + sum(
                vp(j-i, p) for i, j in combinations(rows, 2))

        def tree(rows, modulus):
            if len(rows) == 1:
                return [weights[rows[0]]]
            children = {}
            for i in rows:
                children.setdefault(i % (p*modulus), []).append(i)
            costs = sorted(x for child in children.values()
                           for x in tree(child, p*modulus))
            return [x+i for i,x in enumerate(costs)] if modulus > 1 else costs

        best = sum(tree(range(length), 1)[:k])
        if length <= 8:
            assert best == min(map(energy, combinations(range(length), k)))
        sums.append(k*b + best - energy(range(k)))
    return [y-x for x,y in zip(sums, sums[1:])]


def multiply(a, b, cutoff=None):
    n = len(a)+len(b)-1
    out = [0] * (min(n, cutoff) if cutoff else n)
    for i, x in enumerate(a):
        for j in range(min(len(b), len(out)-i)):
            out[i+j] += x*b[j]
    return out


def power(a, n, cutoff=None):
    out = [1]
    while n:
        if n % 2:
            out = multiply(out, a, cutoff)
        n //= 2
        if n:
            a = multiply(a, a, cutoff)
    return out


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


@cache
def phi(d):
    f = [-1] + [0]*(d-1) + [1]
    for e in divisors(d)[:-1]:
        g = phi(e)
        q = [0]*(len(f)-len(g)+1)
        for i in reversed(range(len(q))):
            q[i] = f[i+len(g)-1]
            for j, c in enumerate(g):
                f[i+j] -= q[i]*c
        assert not any(f)
        f = q
    return tuple(f)


def crt_matrix(a):
    """Reduce each monomial directly, using low-to-high coefficients."""
    factors = [power(phi(d), n) for d,n in a.items()]
    dimension = sum(len(f)-1 for f in factors)
    rows = []
    for f in factors:
        v = [1]+[0]*(len(f)-2)
        cols = []
        for _ in range(dimension):
            cols.append(v)
            v = [x-v[-1]*c for x,c in zip([0]+v[:-1], f)]
        rows.extend(zip(*cols))
    return rows


def pivots(matrix, p, precision):
    """Eliminate at a minimum-valuation pivot over Z/(p^precision)."""
    mod = p**precision
    a = [[x % mod for x in row] for row in matrix]
    n = len(a)
    vals = []
    for k in range(n):
        e, i, j = min((vp(a[i][j], p), i, j)
                      for i in range(k,n) for j in range(k,n))
        assert e < precision
        vals.append(e)
        a[i], a[k] = a[k], a[i]
        for row in a:
            row[j], row[k] = row[k], row[j]
        inverse = pow(a[k][k]//p**e, -1, mod)
        for i in range(k+1, n):
            if a[i][k]:
                c = a[i][k]//p**e * inverse % mod
                for j in range(k, n):
                    a[i][j] = (a[i][j]-c*a[k][j]) % mod
                assert a[i][k] == 0
    return [e for e in vals if e]


def compare_smith():
    count = 0
    for N in (2, 3, 5, 6, 10, 15, 30):
        for trial in range(1,7):
            a = {d: trial if trial <= 3 else 1+(trial*d+d//2) % 5
                 for d in divisors(N)}
            matrix = crt_matrix(a)
            for p in divisors(N):
                if len(divisors(p)) != 2:
                    continue
                expected = []
                for d in divisors(N//p):
                    for j in range(min(p-1, a[d])):
                        length = 1+(a[d]-1-j)//(p-1)
                        expected.extend(block(p,length,a[p*d]) * (len(phi(d))-1))
                assert sorted(expected) == pivots(matrix, p, 16)
                count += 1
    assert block(2,3,3) == [1,4,4]
    print(count, 'local comparisons with full cyclotomic matrices')


def threshold(p, n):
    v = vp(factorial(n-1), p)
    return n + v - int(p == 2 and n >= 4 and n % 2 == 0 and v % 2 == 0)


def substitution(p, n, r):
    # In u = X^M-1 test divisibility of Phi_p((1+u)^p)^r by
    # Phi_p(1+u)^n through degree n-1. The divisor constant is p^n.
    g = power([comb(p, i+1) for i in range(p)], n, n)
    num = power([sum(comb(p*j,i) for j in range(p)) for i in range(n)], r, n)
    for i in range(n):
        c, rem = divmod(num[i], g[0])
        if rem:
            return False
        for j in range(n-i):
            num[i+j] -= c*g[j]
    return True


def compare_lifts():
    count = 0
    for p in (2,3,5,7,11,13):
        for n in range(1,41):
            r = threshold(p,n)
            for a in sorted({n, max(n,r-1), r, r+1}):
                assert substitution(p,n,a) == (a >= r)
                count += 1
    assert threshold(2,8) == 11
    print(count, 'power substitutions including p=2, n=8')


def binomial_integer(a, i):
    return prod(a-j for j in range(i)) // factorial(i)


def check_pairing():
    """Compare coefficient division in the projective ring with the residue formula."""
    comparisons = 0
    for p in (2, 3, 5, 7, 11, 13):
        for n in range(1, 19):
            theta = power([comb(p,i+1) for i in range(p)], n, n)
            beta = n+vp(factorial(n-1), p)
            for j in range(1-n, n+1):
                coeff = [binomial_integer(j+n-1, i) for i in range(n)]
                for i in range(n):
                    c = Fraction(coeff[i], theta[0])
                    for h in range(1,n-i):
                        coeff[i+h] -= c*theta[h]
                expected = Fraction(prod(j+n-i*p for i in range(1,n)),
                                    p**n * factorial(n-1))
                assert c == expected
                assert vp(c.denominator,p) <= beta
                if j == 1-n:
                    assert vp(c.denominator,p) == beta
                comparisons += 1
    print(comparisons, "index pairings verified by exact division")


def check_euler():
    """Compare permutation cycles with cyclotomic residue degrees at good primes."""
    count = 0
    for m in (1, 2, 3, 5, 6, 10, 15, 21, 30, 35, 42):
        for q in (2, 3, 5, 7, 11, 13, 17):
            if m % q == 0:
                continue
            remaining = set(range(m))
            cycles = []
            while remaining:
                i = min(remaining)
                a, length = i, 0
                while a in remaining:
                    length += 1
                    remaining.remove(a)
                    a = q*a % m
                assert a == i
                cycles.append(length)
            degrees = []
            for d in divisors(m):
                f = next(f for f in range(1, d+1) if (q**f-1) % d == 0)
                multiplicity, rem = divmod(len(phi(d))-1, f)
                assert rem == 0
                degrees.extend([f] * multiplicity)
            assert sorted(cycles) == sorted(degrees)
            count += 1
    print(count, "Euler factor cycle decompositions verified")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    compare_smith()
    compare_lifts()
    check_pairing()
    check_euler()
