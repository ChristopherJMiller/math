"""Finite tests for M0048. Run with assertions enabled, using the standard library."""

from fractions import Fraction as F
from math import comb, factorial, gcd, lcm, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

upper = [2,3,6,38,42,57,63,78,82,114,117,118]
lower = [20,24,30,48,60,72,90,96,100]
auxiliary = [40,80]
signed = {**{x:1 for x in upper}, **{x:-1 for x in lower}}
D=120
units = [u for u in range(1,D) if gcd(u,D)==1]
# Auxiliary positions on the denominator-120 example. Higher denominators
# can be excluded here by placing their numerator at 1, before the first jump.
invisible = []
for d in range(2,D+1):
    for a in range(1,d):
        if gcd(a,d)!=1 or (a*D%d==0 and a*D//d in signed):
            continue
        m = lcm(D,d)
        for k in range(1,m):
            if gcd(k,m)!=1:
                continue
            p = sum(v for x,v in signed.items() if k*x%D*d < k*a%d*D)
            assert 0<=p<=3
            if p==0 or p==3:
                break
        else:
            invisible.append(F(a,d))
assert invisible == [F(1,3),F(2,3)]
print('Only invisible candidates:',invisible)

prefixes=[
    (1,[2,3,6],3),
    (1,[2,3,6,20,24,30],0),
    (67,[2,20],0),
    (71,[78,100],0),
    (71,[2,24,78,100],0),
    (73,[20,38,48,117],0),
    (73,[2,20,30,38,48,117],0),
    (91,[20,78],0)
]
for p in [1, 1447, 1451, 1453, 1459]:
    s=F(1,20*p)
    moving = sorted((z+i)/j for j in range(1,4) for z in [s,1-s] for i in range(j))
    labels={x:F(x,D) for x in lower+auxiliary}
    labels.update(zip(upper,moving))
    assert len(set(labels.values()))==23
    if p==1: assert all(F(x,D)==y for x,y in labels.items())
    for u,prefix,total in prefixes:
        k = u if p==1 else u*p + (u*(1-p)-1)%60+1
        assert gcd(k,p*D)==1
        assert k%60 == u%60 and abs(k*s-F(u,20)) < F(1,240)
        ordered = sorted(labels,key=lambda x:k*labels[x]%1)
        assert sorted(ordered[:len(prefix)])==prefix
        assert sum(signed[x] for x in prefix)==total
    assert (p*D*(labels[20]-labels[78]))%3==2
print('Forced prefixes verified at p=1 and sample larger primes.')

def poch(a,n):
    return prod(a+i for i in range(n))

def c(n,s):
    return prod((poch(s,j*n)*poch(1-s,j*n)*factorial(j*n))
            /(factorial((3+j)*n)*factorial(n)) for j in (1,2,3))

def vandermonde(n,s):
    # Expand (x-y)^(2n) (x-z)^(2n) (y-z)^(2n) against three binomial series.
    A=[F(1)]
    for i in range(1,6*n+1):
        A.append(A[-1]*(i-s-n)/i)
    return sum((-1)**(n+i+j+k)*comb(2*n,i)*comb(2*n,j)*comb(2*n,k)
            *A[2*n+i+j]*A[4*n-i+k]*A[6*n-j-k]
            for i in range(2*n+1) for j in range(2*n+1) for k in range(2*n+1))

for s in [F(1,20), F(1,20*1447),F(5,13)]:
    for n in range(5):
        assert c(n,s)==vandermonde(n,s)
print('Fifteen direct Vandermonde coefficient checks passed.')

# Additional checks for the all-sufficiently-large-denominators argument in M0048.
for q in (20, 20*1447, 65537, 2**20, 3**12, 5**8, 2*65537, 60*65537):
    Dq = lcm(60,6*q)
    s=F(1,q)
    moving = sorted((z+i)/j for j in range(1,4) for z in [s,1-s] for i in range(j))
    labels={x:F(x,D) for x in lower+auxiliary}
    labels.update(zip(upper,moving))
    assert len(set(labels.values()))==23
    for u,prefix,total in prefixes:
        k = next(v for v in range(u,u*q//20+q//240+1,60) if gcd(v,Dq)==1 and abs(240*v-12*u*q)<q)
        ordered = sorted(labels,key=lambda x:k*labels[x]%1)
        assert sorted(ordered[:len(prefix)])==prefix
        assert sum(signed[x] for x in prefix)==total
    assert Dq*(labels[20]-labels[78]) == -Dq//2+20//gcd(10,q)
    assert (Dq*(labels[20]-labels[78]))%3!=0
print('Additional denominator and period checks passed.')
