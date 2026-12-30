"""Check the dyadic classification and first failure in M0040 on a finite box."""
from fractions import Fraction
from itertools import product
from math import inf, prod

def v(x):
    if not x:
        return inf
    a, b = x.numerator, x.denominator
    return (a & -a).bit_length() - (b & -b).bit_length()

def predict(A, B, l):
    N = l*(2*A+l)-B
    if N % 4:
        return 1, 2-v(N)
    if (N//4-B) % 2:
        return 2, 2
    if B % 2 and A % 2:
        C, D = ((l*l+9*B, A*A+121*B) if B % 8 == 7
                else (3*l*l-B, A*A-3*B))
        return min(2*v(C)-2, 2*v(D)-3), 2
    if (B % 2 and B % 8 != 1) or (not B % 2 and not A % 2 and N % 16):
        return 3, 2
    return inf, 0

def check(A, B, l, limit):
    S, e = predict(A, B, l)
    L = 1 << S if S != inf else limit+1
    vals = [Fraction(1)]
    for i in range(limit):
        old = vals[i-1] if i else 0
        vals.append(((A*i*(i+1)+l)*vals[i]-B*i*i*old)/(i+1)**2)
    first = next((i for i,x in enumerate(vals) if v(x)<0), limit+1)
    assert first == min(L, limit+1), (A, B, l, first, S)
    for n,x in enumerate(vals):
        m, r = divmod(n, L)
        bits = [j for j in range(r.bit_length()) if (r>>j)&1]
        h = sum(v(vals[1<<j])>0 for j in bits)
        base = -e*m-2*(m-bin(m).count("1"))
        assert v(x) >= base+h and (h or v(x)==base), (A, B, l, n)
        if S == inf and not B % 2:
            rhs = prod(int(v(vals[1<<j])==1) + A*((n>>(j+1))&1)
                       for j in bits)
            assert int(v(x)==len(bits)) == rhs % 2, (A, B, l, n)

for triple in product(range(16), repeat=3):
    check(*triple, 32)
for A,B in [(11,-1), (9,27)]:
    for a,d in [(0,0), (4,0), (0,4), (4,4), (8,4), (4,8),
                (8,8), (0,8), (16,0), (16,16), (0,16), (32,16)]:
        check(A+a,B,3+d,512)
print("4120 triples passed")
