"""Finite controls for M0046. Run with ordinary Python 3.11+."""
from itertools import combinations, product
from math import factorial, gcd, lcm
from functools import cache


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def add(*fs):
    v = [0] * max(map(len, fs))
    for f in fs:
        for i, x in enumerate(f):
            v[i] += x
    return trim([x % p for x in v])


def scale(c, f):
    return trim([(c*x) % p for x in f])


def mul(f, g):
    v = [0] * (len(f) + len(g))
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                v[i+j] += x*y
    return trim([x % p for x in v])


def delta(f):
    return trim([(i*x) % p for i, x in enumerate(f)])


def pgcd(f, g):
    while g:
        r = f[:]
        d = pow(g[-1], -1, p)
        while len(r) >= len(g):
            c = r[-1]*d % p
            n = len(r) - len(g)
            for i, b in enumerate(g):
                r[i+n] = (r[i+n] - c*b) % p
            trim(r)
        f, g = g, r
    return f


def digit(a, b, t):
    v0, v1, d0, d1 = 0, 1, 0, 0
    h = []
    for n in range(p):
        h.append(v1 * pow(factorial(n), -2, p) % p)
        c, w = a*n*(n+1)+t, -b*n**4
        v0, v1, d0, d1 = v1, (c*v1+w*v0)%p, d1, (v1+c*d1+w*d0)%p
    return h, v1, d1


def check_curvature(a, b, t):
    h, V, dV = digit(a, b, t)
    P, T = [1, (-a)%p, b], [0, t, (-b)%p]
    Pp = [1]+[0]*(p-1)+[(-a)%p]+[0]*(p-1)+[b]
    Ppm = [1]
    for _ in range(p-1):
        Ppm = mul(Ppm, P)
    assert mul(Ppm, P) == Pp
    # Apply (delta-N)^p - (delta-N) to the two standard columns
    # with the common denominator P^p.
    M = []
    for col in range(2):
        x, y = ([1], []) if col == 0 else ([], [1])
        for i in range(p):
            x, y = (add(mul(P, delta(x)), scale(-i, mul(delta(P), x)), scale(-1, y)),
                    add(mul(P, delta(y)), scale(-i, mul(delta(P), y)), scale(-1, mul(P, mul(T, x)))))
        if col == 0:
            y = add(y, mul(Pp, T))
        else:
            x = add(x, Ppm)
        M.extend([x, y])
    w, x, y, z = M
    assert add(w, z) == []
    assert add(mul(w, z), scale(-1, mul(x, y))) == scale(-V, [0]*p+Pp)
    if V == 0:
        h2 = mul(P, delta(h))
        assert M == [scale(-1, mul(h, h2)), scale(-1, mul(h2, h2)), mul(h, h), mul(h, h2)]
        assert len(h) == p and len(pgcd(h, h2)) == 1
    return h, V, dV


def root_masks(H):
    # Number of distinct geometric roots in each exact membership class.
    counts = {}
    for n in range(len(H), 0, -1):
        for letters in combinations(H, n):
            g = H[letters[0]]
            for t in letters[1:]:
                g = pgcd(g, H[t])
            s = frozenset(letters)
            count = len(g)-1-sum(m for u, m in counts.items() if s < u)
            assert count >= 0
            if count:
                counts[s] = count
    assert sum(len(s)*n for s, n in counts.items()) == (p-1)*len(H)
    return counts


def primitive(w):
    for d in range(1, len(w)+1):
        if len(w) % d == 0 and w[:d]*(len(w)//d) == w:
            return d


def exact_rank(vectors):
    """Rational row rank by fraction-free elimination."""
    basis = {}
    for vector in vectors:
        x = list(vector)
        for i, y in sorted(basis.items()):
            if x[i]:
                x = [u*y[i]-v*x[i] for u, v in zip(x,y)]
        if any(x):
            basis[next(i for i,v in enumerate(x) if v)] = x
    return len(basis)


@cache
def check_rotations(p, cycle, patterns):
    d = len(cycle)
    rotations = lambda rows: [v[i:]+v[:i] for v in rows for i in range(d)]
    c = exact_rank(rotations(patterns))
    letters = [tuple(int(s == t) for s in cycle) for t in set(cycle)]
    assert c == exact_rank(rotations(letters))  # These tests have <=3 letters.
    M = p**d-1
    values = [sum(p**i*v for i,v in enumerate(row)) for row in patterns]
    degree = M//gcd(M, *values)
    assert degree <= (p+1)**c
    for k in range(1, c+1):
        assert (1+(p-2)//k)**k <= degree
    for e in [d,2*d,3*d]:
        lift = [sum(p**i*row[i%d] for i in range(e)) for row in patterns]
        assert (p**e-1)//gcd(p**e-1,*lift) == degree
    return degree


def check_words(a, b, span):
    # Word periods are taken from simple roots only, hence realizable in Z_p.
    P = {t: h for t in range(p) for h, V, dV in [digit(a,b,t)] if not V and dV}
    counts = root_masks(P)
    checks = 0
    examples = {}
    for n in range(1, span+1):
        for w in product(P, repeat=n):
            for r in range(n):
                cycle = w[r:]
                d = len(cycle)
                if primitive(cycle) != d or (r and w[r-1] == w[-1]):
                    continue
                # Form numerator and denominator degrees of f^(p^d-1)
                # by cancelling each root class. Strip maximal common power.
                M = p**d-1
                vals = {}
                for s in counts:
                    prefix = sum(p**i for i,t in enumerate(w[:r]) if t in s)
                    tail = sum(p**i for i,t in enumerate(cycle) if t in s)
                    vals[s] = M*prefix-p**r*tail
                g = gcd(M, *vals.values())
                D = M//g
                patterns = tuple(tuple(int(t in s) for t in cycle) for s in counts)
                assert D == check_rotations(p, cycle, patterns)
                A = sum(max(0, v)*counts[s] for s,v in vals.items())//g
                H = sum(max(0, -v)*counts[s] for s,v in vals.items())//g
                assert H-A == D
                assert (H == D if r == 0 else D*p**(r-1)<H<=D*p**r)
                assert D*p**r <= 6*H
                assert D >= p-1 and (D == p-1) == (d == 1)
                assert pow(p, d, D) == 1
                assert all(pow(p, k, D) != 1 for k in range(1, d))
                if d == 2:
                    assert D == p*p-1
                elif d > 2:
                    assert 2*D >= p**3-1
                    square = all(sum(t in s for t in cycle)%2 == 0 for s in counts)
                    assert (2*D == p**3-1) == (d == 3 and square)
                if (p,w,r) in [(5,(0,1,4),0),(3,(0,1,0),2),(3,(0,0,1,1),0)]:
                    examples[w] = (D,H,d,r)
                checks += 1
    print('prime',p,'A',a,'B',b,'primitive word checks',checks,'examples (D,H,d,r)',examples)
    if p == 5:
        assert examples[(0,1,4)] == (62,62,3,0)
    return checks


def check_digits(p, a, b, t, n):
    # Independent integer continuant, with no prior assumptions on root simplicity.
    u = []
    v, w, f = 0, 1, 1
    for i in range(n):
        x, r = divmod(w, f*f)
        assert not r
        u.append(x%p)
        v, w, f = w, (a*i*(i+1)+t)*w-b*i**4*v, f*(i+1)
    j = 1
    while j < n:
        h = digit(a%p,b%p,u[j])[0]
        for i in range(0,n,j):
            x = i//j % p
            if i < p*j:
                assert u[i] == h[x]
            else:
                assert u[i] == h[x]*u[i-x*j]%p
        j *= p


if __name__ == "__main__":
    assert __debug__, 'run without -O'
    num, roots, multi, pairs, words, tests = 0,0,0,0,0,0
    for p in (3, 5, 7, 11, 13, 17, 19):
        for a, b in product((0,1), range(1,p)):
            if (a*a-4*b)%p == 0:
                continue
            H = {}
            for t in range(p):
                h, V, dV = check_curvature(a,b,t)
                num += 1
                if not V:
                    H[t] = h
                    roots += 1
                    multi += int(dV == 0)
            for s, t in combinations(H,2):
                assert 3*(len(pgcd(H[s],H[t]))-1) <= 2*p-4
                pairs += 1
        if p in (3,5):
            words += check_words(0,2 if p==3 else 1,7)
        for a,b,t in [(7,-8,2),(9,27,3),(10,9,3),(11,-1,3),(12,32,4),(17,72,6),(0,-16,0)]:
            if b*(a*a-4*b)%p:
                check_digits(p,a,b,t,500)
                tests += 1
    print('curvature tests',num,'accessory roots',roots,'repeated roots',multi,'root pairs',pairs)
    print('word tests', words, 'integer prefixes of length 500',tests)
