"""Finite identities behind the character test. No Collatz or cycle search."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from collections import Counter, defaultdict
from functools import reduce
from operator import xor


def audit(d, r, two_torsion):
    # These are dissociated even for arbitrary relation length with coefficients
    # in {-1,0,1}. Signed representations nevertheless collide.
    n = 1 << d

    def value(a):
        return sum(1 << i for i in a)

    def difference(a, b):
        if two_torsion:
            return reduce(xor, (value(a), value(b)))
        return (value(a) - value(b)) % n

    sets = [list(map(frozenset, combinations(range(d), size)))
            for size in range(r + 1)]
    assert len({value(a) for layer in sets for a in layer}) == sum(map(len, sets))
    # Count raw cross terms, and compare with the formula after cancellation.
    direct = Counter((len(a ^ b), difference(a, b))
                     for a in sets[r] for b in sets[r-1])
    grouped = Counter()
    levels = defaultdict(set)
    reps = Counter()
    for j in range(r):
        size = 2*j + 1
        for u in sets[j+1]:
            for v in sets[j]:
                if u & v:
                    continue
                g = difference(u, v)
                reps[size, g] += 1
                levels[g].add(size)
                grouped[size, g] += comb(d - size, r - j - 1)
    assert grouped == direct
    for (s, g), count in reps.items():
        assert count <= 2**s
    assert sum(v for (s, g), v in direct.items() if s == 1) == d * comb(d-1, r-1)
    assert max(reps.values()) > 1
    if not two_torsion:
        assert max(map(len, levels.values())) > 1
    print("binary vector space" if two_torsion else "cyclic",
          "d", d, "r", r, "raw terms", sum(direct.values()),
          "max representations", max(reps.values()),
          "max distinct levels per frequency", max(map(len, levels.values())))


for torsion in (False, True):
    audit(8, 3, torsion)

# Small examples above only test regrouping. Here check constants in the
# intended range d >= 64r with exact rational arithmetic and no enumeration.
for r in (1, 2, 3, 5, 9, 16, 31):
    for d in (64*r, 91*r+7):
        c0_sq = F(comb(d-1, r-1)**2, comb(d, r)*comb(d, r-1))
        assert c0_sq == F(r*(d-r+1), d*d)
        for j in range(r):
            s = 2*j+1
            ratio = F(comb(d-s, r-1-j), comb(d-1, r-1))
            assert ratio <= F(4*r, d)**j
            assert 4**s * c0_sq * ratio**2 <= F(16*r, d)**s
assert 3**125 > 2**198
assert F(434, 1000) - (2 - F(1584, 1000)) - 2*F(8, 1000) == F(2,1000)
assert F(4,9) - F(1,100) - F(22,10**6) > F(434,1000)
assert 143 < 160
print("Finite identities passed. No asymptotic theorem or novelty check implied.")
