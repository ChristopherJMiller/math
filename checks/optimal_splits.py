"""Exact tests for the finite algebra in the Gaussian splitting manuscript.
Uses only Python's standard library. Run with assertions enabled.
"""
from fractions import Fraction as F


def walsh(v):
    a = v[:]
    h = 1
    while h < len(v):
        for i in range(0, len(v), 2*h):
            for j in range(i, i+h):
                a[j], a[j+h] = a[j]+a[j+h], a[j]-a[j+h]
        h *= 2
    return a


def mat_transform(a):
    return list(zip(*[walsh(list(col)) for col in zip(*map(walsh, a))]))


def probe(x, y):
    w = 1 - 2*(x & 1)
    ww = 1 - 2*(y & 1)
    u = 1 - 2*((x >> 1) & 1)
    uu = 1 - 2*((y >> 1) & 1)
    z = (x | y) >> 2
    if not z:
        return 0
    j = (z & -z).bit_length()+1
    return w*ww*((u-uu)//2)*(((y >> j) & 1)-((x >> j) & 1))


for n in range(1, 6):
    q = 1 << (n+2)
    p = [[probe(x,y) for y in range(q)] for x in range(q)]
    assert all(sum(row) == 0 for row in p)
    assert all(p[x][y] == p[y][x] and abs(p[x][y]) <= 1
               for x in range(q) for y in range(q))
    # Exact idealized L values (without the common c_0). These do not
    # replace the estimate for the true Gaussian moments in Lemma 3.1.
    rates = [sum(16**(i+1) for i in range(n+2) if (s >> i) & 1)
             for s in range(q)]
    coeff = mat_transform(p)
    assert all(v == 0 for v in coeff[0])
    C = [[F(rates[t]*coeff[s][t],q*q*(rates[s]+rates[t])) if coeff[s][t] else F(0)
          for t in range(q)] for s in range(q)]
    for s in range(q):
        for t in range(q):
            assert rates[s]*C[s][t] == rates[t]*C[t][s]
            assert C[s][t]+C[t][s] == F(coeff[s][t],q*q)
    physical = mat_transform(C)
    assert physical[0][2] <= -F(3*n,10)
    print("n",n,"q",q,"idealized test entry",round(float(physical[0][2]),6))


def matmul(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]


def transpose(A):
    return list(map(list,zip(*A)))


def diag(x,y):
    return [[F(x),0],[0,F(y)]]


def add(A,B):
    return [[i+j for i,j in zip(a,b)] for a,b in zip(A,B)]


def times(t,A):
    return [[t*v for v in row] for row in A]


def trace(A):
    return A[0][0]+A[1][1]


# Noncommuting two-dimensional check of the skew cancellation and trace
# remainder in Lemma 5.1. Build the square root first. Here M is an
# arbitrary positive diagonal matrix, not an asserted moment matrix.
M, D = diag(1,2), diag(3,5)
Mi = diag(1,F(1,2))
S = [[F(5,8), F(1,8)], [F(1,8), F(11,8)]]
R0 = matmul(Mi,S)
assert matmul(M,R0)==S
assert transpose(S)==S and R0!=transpose(R0)
X = add(M,times(-1,S))
P = add(matmul(M,M), times(-1,matmul(S,S)))
assert P[0][0]>0 and P[0][0]*P[1][1]>P[0][1]**2
assert add(matmul(M,X),matmul(X,M))==add(P,matmul(X,X))
G = matmul(D,Mi)
assert 2*trace(matmul(D,X)) == trace(matmul(G,P))+trace(matmul(G,matmul(X,X)))
for a in (1,-3,10**100):
    K=[[0,a],[-a,0]]
    assert trace(matmul(transpose(K),S)) == 0

# Verify small address matrices and the antisymmetric moment cancellation.
for k in range(1,4):
    m = 2**(2*k)
    def quadratic(x):
        return (-1)**(((x & (2**k-1)) & (x >> k)).bit_count())
    H = [[quadratic(a^b) for b in range(m)] for a in range(m)]
    assert all(sum(row) == 2**k for row in H)
    assert matmul(H,transpose(H))==[[m*int(a==b) for b in range(m)] for a in range(m)]
    for a in range(m):
        for b in range(m):
            assert H[a][b]==H[b][a]
            assert (a^(a^b),b^(a^b)) == (b,a)

# Opposite orders in the two-layer quadratic model.
for n in range(1,5):
    d=n+2
    s=1<<d
    coeff=mat_transform([[probe(x,y) for y in range(s)] for x in range(s)])
    def weight(j,k):
        return sum(16**(i+1) for i in range(2*d) if ((j*s+k)>>i)&1)
    v=F(0)
    for j in range(s):
        for k in range(s):
            if not coeff[j][k]:
                continue
            assert j and k and coeff[j][k]==coeff[k][j]
            m=F(weight(k,j),weight(k,j)+weight(j,k))
            v += F(coeff[j][k],s*s)*m*(-1 if (k&2) else 1)
    assert v<=-F(n,4)
    print("lift",n,round(float(v),6))

# The conditional means in the alternating sample.
from itertools import product
for q in (4,5,8):
    p=F(1,q)
    for n in (2,4,6,8):
        def conditional(j):
            return sum((-1)**(i+1)*p**max(0,i-j) for i in range(1,n+1))
        for j in range(1,n+1):
            k=q**j
            assert F(k*q,1)/p**(j-1)==(q**j)**2
            assert F(q**j,q-1)==F(q,q-1)/p**(j-1)
            actual=conditional(j)-conditional(j-1)
            expected=(-1)**(j+1)*(1-p)*sum((-p)**i for i in range(n-j+1))
            assert actual==expected and (j%2 or actual<=-F(1,2))
            count=sum(q**i if (j-i)%2 else i+1 for i in range(1,j+1))
            assert count<=4*q**(j-1)
q,k=3,2
for z,v in product(product(range(q),repeat=k),repeat=2):
    for u,r,s in product(range(k),range(k),range(q)):
        zz=tuple((z[(a-u)%k]+v[a])%q for a in range(k))
        rr=(r+u)%k
        assert (z[r]==s)==(zz[rr]==(s+v[rr])%q)
print("PASS: finite identities only. No high-dimensional optimization was run.")
