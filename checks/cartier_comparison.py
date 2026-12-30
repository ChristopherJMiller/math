"""Finite independent series audit of the irreducible counterexamples.
For p=3,5,7,11,13 and m=1,2,3, compute the transformed first and log
solutions, mirror exponential and normalized Frobenius matrix through mp+2.
Use exact rational coefficients. Change beta to p*z^m for positive controls.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from hashlib import sha256

def ord_p(x,p):
    if not x: return float('inf')
    a,b=abs(x.numerator),x.denominator
    s=0
    while not a%p:
        s+=1
        a//=p
    while not b%p:
        s-=1
        b//=p
    return s

def add(x,y):
    return [a+b for a,b in zip(x,y)]
def prod(x,y):
    return [sum(x[j]*y[n-j] for j in range(n+1)) for n in range(len(x))]
def scale(a,x):
    return [a*z for z in x]
def sub(x,y):
    return add(x,scale(-1,y))
def theta(x):
    return [n*v for n,v in enumerate(x)]
def pullback(x,p):
    return [x[n//p] if not n%p else Q(0) for n in range(len(x))]
def divide(x,y):
    ans=[]
    for i,z in enumerate(x):
        ans.append((z-sum(v*y[i-j] for j,v in enumerate(ans)))/Q(y[0]))
    return ans
def exp(x):
    assert not x[0]
    out=[Q(1)]
    for n in range(1,len(x)):
        out.append(sum(i*x[i]*out[n-i] for i in range(1,n+1))/n)
    return out

def run(p,m,unit):
    n=p*m+2
    f=[Q(comb(2*j,j)**2) for j in range(n+1)]
    g=[4*f[j]*sum(Q(1,k) for k in range(j+1,2*j+1)) for j in range(n+1)]
    h=f[:p]+[Q(0)]*(n+1-p)
    b=[Q(0)]*(n+1)
    b[m]=Q(unit)
    a=sub([Q(1)]+[Q(0)]*n,prod(b,divide(theta(h),h)))
    u=add(prod(a,f),prod(b,theta(f)))
    v=add(prod(a,g),prod(b,add(f,theta(g))))
    assert all(ord_p(x,p)>=1 for x in sub(u,f))
    assert all(ord_p(x,p)>=0 for x in exp(divide(g,f)))
    # Compute using companion solutions and their derivatives directly.
    du=theta(u)
    dv=add(u,theta(v))
    x,y,r,s=[pullback(w,p) for w in [u,v,du,dv]]
    det=sub(prod(x,s),prod(y,r))
    rows=[]
    for z,t in [(u,v),(du,dv)]:
        rows.append((divide(sub(prod(z,s),scale(p,prod(t,r))),det),
                     divide(sub(scale(p,prod(t,x)),prod(z,y)),det)))
    assert all(ord_p(c,p)>=0 for row in rows for a0 in row for c in a0)
    fail=lambda w,v:next((i for i,a0 in enumerate(w) if ord_p(a0,p)<v),None)
    assert fail(exp(divide(v,u)),0)==(m*p if unit==1 else None)
    assert fail(rows[0][1],1)==(m*p if unit==1 else None)
    assert ord_p(rows[0][1][m*p]+unit,p)>=1
    if unit!=1:
        assert fail(sub(rows[0][0],h),1) is None and fail(rows[1][1],1) is None

if __name__=='__main__':
    assert __debug__
    print('M0043',sha256((Path(__file__).resolve().parents[1] / 'preprints/cartier-invariance-does-not-determine-the-canonical-coordinate-2026-12-30/build/main.tex').read_bytes()).hexdigest())
    for p in (3,5,7,11,13):
        for m in (1,2,3):
            run(p,m,1)
            run(p,m,p)
        print('p =',p,'passed for m=1,2,3 with both gauge choices')
    # Additional fixed irreducible example f(z(1-4z))/(1-4z).
    for p in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]:
        n=4*p+1
        a=[4**j for j in range(n+1)]
        for j in range(1,n+1):
            term=comb(2*j,j)**2
            for i in range(min(j-1,n-j)+1):
                a[j+i]+=term*comb(j-1,i)*(-4)**i
        assert all((a[p*k]-a[k])%p==0 for k in range(5))
        assert (a[p+1]-a[1]**2+16)%p==0 and (a[p+1]-a[1]**2)%p
    print('Fixed irreducible example passed for 19 odd primes through 71.')
