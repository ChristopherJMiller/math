"""Exact tests of the recurrence roots in M0040, plus finite perturbation and digit examples. Standard Python 3, no dependencies."""
from math import isqrt


def isprime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def block(a, b, t, p):
    prev, cur = 0, 1
    for j in range(p):
        prev, cur = cur, ((a*j*(j+1)+t)*cur - b*j**4*prev) % p
    return cur


def gradient(a, b, t, p):
    prev, cur = 0, 1
    older, deriv = (0, 0, 0), (0, 0, 0)
    for j in range(p):
        weights = (j*(j+1)*cur, -j**4*prev, cur)
        v, w = a*j*(j+1)+t, -b*j**4
        older, deriv = deriv, tuple((v*d+w*e+h) % p
                                    for d, e, h in zip(deriv, older, weights))
        prev, cur = cur, (v*cur+w*prev) % p
    return deriv


# Triple, witness prime, partial derivatives in A, B, lambda order.
cases = [
    ((7, -8, 2), 71, (11, 55, 11)),
    ((7, -8, 2), 463, (311, 252, 233)),
    ((9, 27, 3), 7, (5, 0, 6)),
    ((10, 9, 3), 71, (56, 42, 11)),
    ((10, 9, 3), 463, (278, 244, 233)),
    ((11, -1, 3), 3, (0, 0, 2)),
    ((11, -1, 3), 19, (10, 15, 5)),
    ((12, 32, 4), 29, (18, 6, 24)),
    ((12, 32, 4), 37, (27, 12, 23)),
    ((17, 72, 6), 71, (19, 54, 11)),
    ((17, 72, 6), 463, (225, 147, 233)),
    ((0, -16, 0), 29, (13, 0, 24)),
    ((0, -16, 0), 37, (1, 0, 23)),
]


def check_roots():
    for (a, b, t), p, grad in cases:
        assert isprime(p) and b % p
        roots = [x for x in range(p) if block(a, b, x, p) == 0]
        assert roots == [t % p], ((a, b, t), p, roots)
        actual = gradient(a, b, t, p)
        assert actual == grad and actual[-1], (a, b, t, p, actual)
        print((a, b, t), p, roots, actual)
    for p, expected in [(37, 23), (103, 41)]:
        assert isprime(p)
        assert all(block(0, b, 1, p) != 0 for b in range(1, p))
        assert gradient(0, 1, 0, p)[-1] == expected
        print('A=0 all units pass at', p, 'with derivative at B=1', expected)


def failed_level(a, b, t, p, last):
    # V_n mod p^cap suffices for every power through p^last.
    cap = 2*(p**last-1)//(p-1)+1
    mod = p**cap
    prev, cur = 0, 1
    s = 0
    n = 1
    for j in range(p**last):
        prev, cur = cur, ((a*j*(j+1)+t)*cur - b*j**4*prev) % mod
        if j+1 == n:
            if cur % (p**(2*(n-1)//(p-1))):
                return s
            s += 1
            n *= p
    return None


def check_perturbations():
    count = 0
    for tr, p, grad in cases:
        if p > 71:
            continue
        for k in range(1, 6 if p <= 19 else 4):
            for vec in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, -3, 5)]:
                if sum(i*j for i, j in zip(grad, vec)) % p:
                    new = tuple(j+p**k*i for j, i in zip(tr, vec))
                    s = k//2+1
                    assert failed_level(*new, p, s) == s, (tr, p, k, vec)
                    count += 1
    print(count, 'transverse perturbation checks')


def ord2(n):
    return (n & -n).bit_length()-1 if n else float('inf')


def check_dyadic():
    for a in range(16):
        for b in range(0, 16, 2):
            for t in range(16):
                ok = t % 2 == 0 and (b % 8 == 0 if a % 2 else
                                      (2*a*t+t*t-b) % 16 == 0)
                assert (failed_level(a, b, t, 2, 3) is None) == ok, (a, b, t)
    for a, b in [(7, -8), (17, 72), (1, 0), (3, 40), (-5, -24)]:
        digits = set()
        for t in range(0, 512, 2):
            prev, cur = 0, 1
            vals = [0]
            for j in range(128):
                prev, cur = cur, (a*j*(j+1)+t)*cur - b*j**4*prev
                n = j+1
                w = bin(n).count('1')
                vals.append(ord2(cur) - 2*(n-w))
                assert vals[-1] >= w
            ds = tuple(int(vals[1 << s] == 1) for s in range(8))
            if (a, b, t) in [(7, -8, 2), (17, 72, 6)]:
                assert all(ds)
            digits.add(ds)
            for n in range(1, 129):
                ok = all(ds[s] != (n >> (s+1)) % 2
                         for s in range(8) if (n >> s) % 2)
                assert (vals[n] == bin(n).count('1')) == ok, (a, b, t, n)
        assert len(digits) == 256
    print('Dyadic checks through level 3 on residue classes and through n=128 on five families')


if __name__ == '__main__':
    check_roots()
    check_perturbations()
    check_dyadic()
