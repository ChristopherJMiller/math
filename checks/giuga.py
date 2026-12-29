"""Small exact checks for Products, Carries and Rank. Run with Python 3.11+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt, prod


def primes(limit):
    return [p for p in range(2, limit + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def products():
    data = primes(59) + [30, 858, 1722, 66198]
    for n in data:
        support = [p for p in data[:17] if n % p == 0]
        assert prod(support) == n
        assert all(n // p % p == 1 for p in support)
    pairs = Counter(map(prod, combinations_with_replacement(data, 2)))
    assert len(pairs) == 231
    triples = Counter(map(prod, combinations_with_replacement(data, 3)))
    assert {x: m for x, m in triples.items() if m > 1} == {246246: 2}
    assert 858 * 7 * 41 == 1722 * 11 * 13 == 246246
    for a, b, c in combinations(data, 3):
        assert any(sum(x % p == 0 for x in (a, b, c)) == 1 for p in data[:17])
    print("21 integers, 231 pair products, one repeated triple product")


def carries():
    for n in (6, 30, 231, 561, 858, 1722):
        factors = [p for p in primes(n) if n % p == 0]
        assert prod(factors) == n
        u = {p: pow(n // p, -1, p) for p in factors}
        def height(x):
            h = sum((n // p) * (u[p] * x % p) for p in factors) - x
            assert h >= 0 and h % n == 0
            return h // n
        defect = [height(x) + height(n-1-x) - height(n-1) for x in range(n)]
        assert min(defect) == 0
        assert Fraction(sum(defect), n).denominator == prod(p for p in factors if u[p] > 1)
        for d in range(1, n):
            if (n-1) % d:
                continue
            sample = defect[:n-1:(n-1)//d]
            total = 0
            for p, v in u.items():
                count = sum(v * (t * ((n-1)//d)) % p > p-v for t in range(d))
                representable = any((p-i*d) % v == 0 for i in range(p//d+1))
                assert (count == 0) == representable
                assert (count - gcd(d, v) + 1) % 2 == 0
                total += count
            assert total == sum(sample)
            if d == factors[-1]-1:
                assert (total == 0) == all(v == 1 for v in u.values())
            if n == 231 and d == 10:
                assert sample[1] == 2
    print("Reflection and sampling checks passed on six squarefree inputs")


def prefix():
    pool = primes(1000)
    for j in range(4):
        for chosen in combinations((3, 5, 7), j):
            if any((q-1) % p == 0 for p in chosen for q in chosen):
                continue
            rest = [q for q in pool if q > 7 and all((q-1) % p for p in chosen)]
            first = list(chosen) + rest[:64-j]
            mass = sum(Fraction(1, p) for p in first)
            assert len(first) == 64 and mass < Fraction(15, 16)
            print(chosen, first[-1], -(-mass.numerator * 10**6 // mass.denominator))


def rank_boundaries():
    # Integer upper bounds for the starting values in the estimates.
    assert 65 * (4 + 2 * 7) + 7 <= 2048
    assert all(2*d*d <= 7 * (2**d - 1) for d in (1, 2, 3))
    k = 128
    assert k - k//2 + 1 >= 65
    assert 7 + k * (4 + 2 * 8) <= k*k
    assert k <= 2**(k//2 - 53)
    assert ((2 + 2*k + 2**(k//4)) * 2**9)**2 < 2**(k-1)
    assert Fraction(1, 4) - 2 * Fraction(1, 512) > Fraction(6, 25)
    print("Rank estimates at k = 128 passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks.")
    products()
    carries()
    prefix()
    rank_boundaries()
