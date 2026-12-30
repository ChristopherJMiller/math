"""Exact finite checks for M0050. Coefficients in ascending order."""
from itertools import permutations
from math import comb, factorial, gcd


def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p) * (1 if p[-1] > 0 else -1)
    return [x // d for x in p]


def common(p, q):
    """Euclidean algorithm over Q, clearing denominators after each step."""
    while q:
        if len(p) < len(q):
            p, q = q, p
            continue
        shifted = [0] * (len(p) - len(q)) + q
        p = primitive([q[-1]*x - p[-1]*y for x, y in zip(p, shifted)])
    return primitive(p[:])


def reflect(p):
    # Substitute 1-t.
    return [(-1)**j * sum(comb(i, j)*p[i] for i in range(j, len(p)))
            for j in range(len(p))]


def factor(n, d, k):
    p = [0] * (k*n + 1)
    for i in range(d + 1):
        p[k*(n-d+i)] = (-1)**i * comb(d, i)
    return p


def trace(n, d, alternating):
    coeff = [0] * (n+1)
    for perm in permutations(range(n)):
        left = set(range(n))
        lengths = []
        while left:
            i = min(left)
            length = 0
            while i in left:
                left.remove(i)
                length += 1
                i = perm[i]
            lengths.append(length)
        closed = len(lengths)-1
        sign = (-1)**(n-len(lengths)) if alternating else 1
        coeff[lengths[0]] += sign * (d if alternating else -d)**closed
    scale = factorial(n-1) * (-1)**(n-1-d if alternating else d)
    assert coeff == [scale*x for x in factor(n, d, 1)]


def check(a, b, n, k):
    f = factor(n, a, k)
    g = reflect(factor(n, b, k))
    h = common(f, factor(n, a, k+1))
    assert h == primitive([0]*(k*(n-a)) + reflect([0]*a + [1]))
    target = primitive([0]*b + reflect([0]*a + [1]))
    assert common(h, g) == target
    if k % 6:
        assert common(f, g) == target
    elif b:
        assert len(common(f, g)) == len(target) + 2*min(a, b)

    N = a+b-1
    p = [0]*(N+1)
    for j in range(b, N+1):
        for i in range(N-j+1):
            p[j+i] += comb(N, j)*comb(N-j, i)*(-1)**i
    assert p[:b] == [0]*b
    assert reflect(p)[:a] == [1] + [0]*(a-1)


if __name__ == '__main__':
    for n in range(2, 8):
        for d in range(n):
            for alt in (False, True):
                trace(n, d, alt)
    count = 0
    for a in range(1, 6):
        for b in range(6):
            m = max(a, b)
            for n in (m+1, m+2):
                for k in range(m, m+6):
                    check(a, b, n, k)
                    count += 1
    print('Signed trace cases: 54')
    print('Polynomial cases:', count)
