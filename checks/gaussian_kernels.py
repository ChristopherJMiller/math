"""Small exact checks for the invariant kernel manuscript. Python 3.11+, assertions on."""
from fractions import Fraction as Fr
from itertools import product


# A regular dihedral action on the eight points of the binary affine 3-space.
points = list(product((0, 1), repeat=3))
s = len(points)
rot = tuple(points.index((x ^ y, y ^ 1, z)) for x, y, z in points)
ref = tuple(points.index((x, y ^ 1, z ^ 1)) for x, y, z in points)
id8 = tuple(range(s))


def compose(a, b):
    return tuple(a[b[i]] for i in id8)


rot2 = compose(rot, rot)
rot3 = compose(rot, rot2)
assert compose(rot, rot3) == compose(ref, ref) == id8
assert compose(ref, compose(rot, ref)) == rot3
perms = [compose(a, b) for a in (id8, rot, rot2, rot3) for b in (id8, ref)]
assert len(set(perms)) == s
assert all(len({p[i] for p in perms}) == s for i in id8)

# Signs of the affine functions. Only this fixed small example is used.
C = {tuple((-1)**((a*x + b*y + c*z + d) % 2) for x, y, z in points)
     for a, b, c, d in product((0, 1), repeat=4)}
assert len(C) == 16 and min(v.count(-1) for v in C if -1 in v) == 4
assert all(tuple(v[p[i]] for i in id8) in C for p in perms for v in C)
assert all(tuple(x*y for x, y in zip(v, w)) in C for v in C for w in C)
rows = list(product(sorted(C), id8))
N = len(rows)


def entry(x, y):
    v, i = x
    w, j = y
    return (v[i]*w[i] + v[j]*w[j])//2


matrix = [[entry(x, y) for y in rows] for x in rows]
assert all(matrix[i][j] == matrix[j][i] for i in range(N) for j in range(N))
for p in perms:
    action = [(tuple(v[p[j]] for j in id8), p.index(i)) for v, i in rows]
    assert all(entry(x, y) == matrix[i][j]
               for i, x in enumerate(action) for j, y in enumerate(action))
for c in C:
    action = [(tuple(x*y for x, y in zip(v, c)), i) for v, i in rows]
    assert all(entry(x, y) == matrix[i][j]
               for i, x in enumerate(action) for j, y in enumerate(action))
delta = Fr(min(sum((x-y)**2 for x, y in zip(a, b))
               for i, a in enumerate(matrix) for b in matrix[:i]), N)
assert delta >= min(Fr(4, s), Fr(s-2, 2*s))


def rank(rows):
    mat = [list(map(Fr, row)) for row in rows]
    r = 0
    for col in range(len(mat[0])):
        pivot = next((j for j in range(r, len(mat)) if mat[j][col]), None)
        if pivot is None:
            continue
        mat[r], mat[pivot] = mat[pivot], mat[r]
        for j in range(r+1, len(mat)):
            if mat[j][col]:
                k = mat[j][col]/mat[r][col]
                mat[j] = [a-k*b for a,b in zip(mat[j], mat[r])]
        r += 1
    return r


# Q projects onto the span of the eight coordinate sign functions.
U = [[v[j] for v,i in rows] for j in id8]
assert all(sum(a*b for a,b in zip(u,v)) == N*int(i==j)
           for i,u in enumerate(U) for j,v in enumerate(U))
# Row j of W is u_j^T times the unnormalized kernel matrix.
W = [[sum(a*b for a,b in zip(u,col)) for col in zip(*matrix)] for u in U]
# ||Q T (1-Q)||_HS^2 = ||Q T||_HS^2 - ||Q T Q||_HS^2.
block = Fr(sum(x*x for row in W for x in row), N**3)
block -= Fr(sum(sum(a*b for a,b in zip(w,u))**2 for u in U for w in W), N**4)
assert rank(matrix) == 2*s
assert block == Fr(s-1,4*s)
print(f'{N} rows, exact rank {2*s}, min squared distance {delta}, off-block energy {block}')

# Inverse theorem margin, using exp(-r/2)<1 and 3/sqrt(2)>2.
assert 3**2 > 2**2 * 2
# Coefficient and derivative identities for selected Chebyshev tests.
for n in (1, 3, 5, 9, 17):
    for b in (Fr(1,8), Fr(1,2), Fr(1), Fr(2), Fr(4)):
        p, q = [Fr(1)], [Fr(0), 1/b]
        for _ in range(1, n):
            z = [Fr(0)] + [2*x/b for x in q]
            for j, v in enumerate(p):
                z[j] -= v
            p, q = q, z
        assert abs(q[1]) == n/b
        assert sum(map(abs, q)) <= (1+2/b)**n
print('Finite checks passed. No asymptotic claim is certified by this script.')
