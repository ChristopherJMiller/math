"""Exact checks for the arithmetic and the example in M0047. No geometric claims tested."""
from fractions import Fraction as F
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

A = (2, 6, 8, 9)
q = F(1, 3)
units = [k for k in range(1, 15) if gcd(k, 15) == 1]
expected = {1: 2, 13: 6, 4: 8, 7: 9}
for k in units:
    cut = 5 * k % 15
    below = [a for a in A if a*k % 15 < cut]
    assert len(below) in (1, 3)
    if k in expected:
        assert below == [expected[k]]
        # Delete this upper entry. At the cut no remaining term can pay for the pole.
        assert all(a*k % 15 > cut for a in A if a != expected[k])
    else:
        assert set(A).difference(below) == {expected[15-k]}
print("Verified all eight unit orderings and all four failed deletions.")

# The primitive, the augmented hypergeometric series, and the Hadamard split.
u = g = t = b = F(1)
for n in range(101):
    assert u / (n+q) == g/q == t*b/q
    num = prod(n+F(a, 15) for a in A)
    u *= num / (n+1)**4
    g *= num * (n+q) / ((n+1)**4 * (n+q+1))
    t *= num / ((n+1)**3 * (n+q+1))
    b *= (n+q)/(n+1)
print("Verified the two coefficient identities through degree 100.")
