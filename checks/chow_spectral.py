"""Finite checks for M0049. Python 3 standard library only."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial

def cycle_lengths(p):
    left=set(range(len(p)))
    while left:
        i=min(left)
        n=0
        while i in left:
            n+=1
            left.remove(i)
            i=p[i]
        yield n

def check_trace(spec,k):
    # spec maps each rational eigenvalue to (multiplicity, parity sign).
    m=max(d for d,s in spec.values())
    n=m+1
    perms=[list(cycle_lengths(p)) for p in permutations(range(n))]
    def g(a,x):
        y=Q(1)
        for b,(d,s) in spec.items():
            if b!=a:
                y*=Q(x-b,a-b)**d
        return y
    count=0
    for a,(d,eps) in spec.items():
        if d!=m: continue
        for t in [-4,0,2,6]:
            result=Q(0)
            for word in product(spec, repeat=k):
                sign=spec[word[0]][1]
                if any(spec[u][1]!=sign for u in word): continue
                def h(x):
                    y=Q(1)
                    for u in word: y*=g(u,x)
                    return y
                v=h(t)
                def f(x):
                    return (t-x)*g(a,x)*h(x)
                traces={l:sum(s*b*f(x)**l for x,(b,s) in spec.items())
                        for l in range(1,n)}
                w=f(t)
                for C in perms:
                    # The first cycle contains slot 1. Only other cycles close.
                    term=v*w**(C[0]-1)
                    for l in C[1:]: term*=traces[l]
                    result+=(-sign)**(n-len(C))*term
            assert result/factorial(n)==Q(eps**m,n)*(t-a)**m*g(a,t)**k
            count+=1
    return count

def check_weierstrass():
    counts=[0,0,0]
    for k in range(11):
        I=[i for i in range(9) if (i-4*k)%11==0]
        J=[j for j in range(13) if (j-6*k)%11==0]
        for u,v in product(range(2**len(I)),range(2**len(J))):
            if not (u or v): continue
            A=[x for i,x in enumerate(I) if u >> i & 1]
            B=[x for j,x in enumerate(J) if v >> j & 1]
            if not A or not B:
                counts[0]+=1
            elif len(B)==1:
                counts[1]+=1
                assert len(A)==1
                i,j=A[0],B[0]
                assert 4*i+2*i==6*i and 6*i+(4*j-6*i)==4*j
            else:
                counts[2]+=1
                if B[0]:
                    A,B=[8-i for i in A],sorted(12-j for j in B)
                assert A==[0] and B==[0,11]
    return counts

def check_fourier():
    # Compare coefficients modulo 1+z+...+z^10, clearing 11^3.
    for a,b,c in product(range(11),repeat=3):
        v=[0]*11
        for j in range(1,11):
            v[(-j*(a+b+c))%11]+=1
        assert [x-v[10] for x in v[:10]] == [11*int((a+b+c)%11==0)-1]+[0]*9

if __name__=='__main__':
    count=0
    for m,sign,k in product(range(1,6),[1,-1],[1,2,3]):
        count+=check_trace({-1:(m,sign),2:(m,-sign),3:(1,sign)},k)
    print('Trace evaluations passed:',count)
    print('Order-11 supports by case (one absent, monomials, binomial):',check_weierstrass())
    check_fourier()
    print('Fourier coefficients passed:',11**3)
