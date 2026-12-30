"""Check the orthogonal example by exact trivariate series division.

Compare [x^n y^n w^n] R for 0<=n<=12 to a univariate product, using
binomial series for the two radicals. Also reject a missing power of w.
Uses only the standard library. This does not test irreducibility.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

N = 12
zero=(0,0,0)
one={zero:F(1)}
x,y,u=[{tuple(int(i==j) for i in range(3)): F(1)} for j in range(3)]

def add(*args):
    d={}
    for z in args:
        for e,c in z.items():
            d[e]=d.get(e,0)+c
    return {e:c for e,c in d.items() if c}

def scale(n,z):
    return {e:n*c for e,c in z.items() if n*c}

def mul(z,t):
    d={}
    for (a,b,c),v in z.items():
        for (i,j,k),w in t.items():
            e=a+i,b+j,c+k
            d[e]=d.get(e,0)+v*w
    return {e:c for e,c in d.items() if c}

def power(z,k):
    a=one
    for _ in range(k):
        a=mul(a,z)
    return a

def numerator_and_denominator():
    s=add(scale(F(3,4),one),mul(x,y))
    v=add(one,scale(-1,s))
    c=F(64,27)
    D=add(one,scale(-4,mul(x,power(add(one,y),2))))
    a=mul(power(add(one,u),4),power(D,2))
    b=scale(c,mul(mul(s,v),add(one,v)))
    P=add(power(add(a,scale(-1,b)),2),scale(-4*c*c,mul(power(s,2),power(v,3))))
    assert all(i+k>=1 for i,j,k in P)
    den={(i,j,i+k-1):r for (i,j,k),r in P.items()}
    num={(i,j,i+k):k*r for (i,j,k),r in P.items() if k}
    assert den[zero] and all(e>=0 for point in den for e in point)
    return num,den

def diagonal(num,den,add_one=True):
    values={}
    terms=[(e,c) for e,c in den.items() if e!=zero]
    for i,j,k in product(range(N+1),repeat=3):
        s=num.get((i,j,k),0)
        for (a,b,c),v in terms:
            if a<=i and b<=j and c<=k:
                s-=v*values[i-a,j-b,k-c]
        values[i,j,k]=s/den[zero]
    return [values[i,i,i]+int(i==0 and add_one) for i in range(N+1)]

def times(a,b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]

def binomial(y,e):
    # Expansion of (1+y)^e for y(0)=0.
    assert not y[0]
    a=[1]+[0]*N
    z=a[:]
    for j in range(1,N+1):
        z=[v*(e-j+1)/j for v in times(z,y)]
        a=[u+v for u,v in zip(a,z)]
    return a

def reference(reciprocal=False):
    # h = ((1+4t/3)(1-4t))^(1/4) ((2+sqrt(1-4t))/3)^(1/2)
    t=[0,-4]+[0]*(N-1)
    r=binomial(t,F(1,2))
    r[0]-=1
    s=binomial([v/3 for v in r],F(1,2))
    f=binomial([0,F(-8,3),F(-16,3)]+[0]*(N-2),F(1,4))
    h=times(s,f)
    if reciprocal:
        # k/h^0 = ((3/4)/s) * (1-4t)^(-3/2) * h^(-3)
        h[0]-=1
        inv=binomial([0,F(4,3)]+[0]*(N-1),F(-1))
        h=times(times(inv,binomial(t,F(-3,2))),binomial(h,F(-3)))
    return times(h,[comb(2*j,j)**2 for j in range(N+1)])

if __name__=='__main__':
    assert __debug__
    num,den=numerator_and_denominator()
    target=reference()
    got=diagonal(num,den)
    assert got==target
    assert den[zero]==F(32,9)
    other=diagonal({zero:den[zero]},den,False)
    assert other==reference(True) and other[1]==F(35,3) and other!=target
    print('Reciprocal witness:',', '.join(map(str,other[:4])))
    wrong={(i,j,k-1):v for (i,j,k),v in num.items()}
    assert diagonal(wrong,den)!=target
    print('Matched all',N+1,'coefficients. Rejected the changed numerator.')
    print('Initial terms:',', '.join(map(str,got[:6])))
