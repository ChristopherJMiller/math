"""Exact finite tests for Detecting Kimura finiteness with a single hook Schur functor."""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial


def cycles(p):
    left = set(range(len(p)))
    while left:
        i = min(left)
        cycle = []
        while i in left:
            left.remove(i)
            cycle.append(i)
            i = p[i]
        yield cycle


@lru_cache(None)
def hook(p):
    """Characters of all hooks from det(1+t*p) divided by 1+t."""
    poly = [1]
    for orbit in cycles(p):
        degree = len(orbit)
        new = poly + [0] * degree
        for i, coeff in enumerate(poly):
            new[i+degree] -= (-1)**degree * coeff
        poly = new
    for i in range(1, len(poly)):
        poly[i] -= poly[i-1]
    assert poly.pop() == 0
    return tuple(poly)


def parity(n):
    # On a 1|1 space compute traces with the retained basis letter fixed.
    totals = [[0, 0] for _ in range(n)]
    for p in permutations(range(n)):
        parts = list(cycles(p))
        for label in product((0, 1), repeat=len(parts)):
            exponent = sum(bit*(len(c)-1) for bit, c in zip(label, parts))
            for b, char in enumerate(hook(p)):
                totals[b][label[0]] += (-1)**exponent * char
    for b, row in enumerate(totals):
        d = [Fraction(comb(n-1, b)*x, factorial(n)) for x in row]
        assert min(d) >= 0 and sum(d) == 2*comb(n-1, b)
        full_cycle = tuple(range(1, n)) + (0,)
        assert hook(full_cycle)[b] == (-1)**b
    return n


def blocks(n, r):
    # Calculate the exact trace of SQ in the proposed target irreducible.
    traces = [[0, 0] for _ in range(n)]
    for block in permutations(range(r)):
        sign = (-1)**(r-len(list(cycles(block))))
        for internal in product(permutations(range(n)), repeat=r):
            p = tuple(block[i]*n + internal[i][j]
                      for i in range(r) for j in range(n))
            for b in range(n):
                weight = 1
                for q in internal:
                    weight *= hook(q)[b]
                for alternate in (0, 1):
                    delta = (alternate-b) % 2
                    L = b*r + delta*(r-1)
                    traces[b][alternate] += weight*sign**alternate*hook(p)[L]
    for b, row in enumerate(traces):
        for x in row:
            rank = Fraction(comb(n-1, b)**r*x, factorial(n)**r*factorial(r))
            assert rank.denominator == 1 and rank >= 1
    return 2*n


if __name__ == '__main__':
    print('Hook parity and full-cycle cases:', sum(map(parity, range(1, 8))))
    sizes = [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2)]
    print('Positive block ranks:', sum(blocks(*pair) for pair in sizes))
