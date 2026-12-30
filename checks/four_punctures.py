"""Exact controls for the four-puncture recurrence. No external inputs.
Check coefficients 0..20 for the six rows and three harmonic twists,
and the minimal-size rational presentations for the first three powers
through degree 3. No finite test certifies minimality or the classification.
"""
from itertools import product
from fractions import Fraction as Q
from math import comb


def multiply(a,b,limit=None):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            e=tuple(k+l for k,l in zip(i,j))
            if limit is None or max(e)<=limit:
                out[e]=out.get(e,0)+x*y
    return {i:x for i,x in out.items() if x}


def add(a,b,scale=1):
    c=a.copy()
    for i,x in b.items():
        c[i]=c.get(i,0)+scale*x
    return {i:x for i,x in c.items() if x}


def value(a,b,l,n):
    u=[1]
    for j in range(n):
        u.append(Q((a*j*(j+1)+l)*u[j]-b*j*j*u[j-1],(j+1)**2))
    return u


def test_orbit(a,b,l):
    L=a-3*l
    U=a*a-3*b
    V=2*a**3-9*a*b
    return bool(b*(a*a-4*b)) and (U*V==0 if not L else
            (U==73*L**2 and V==1190*L**3) or (U==31*L**2 and 8*V==2761*L**3))


def optimal(W,m,n):
    # The polynomial 1-D in x0,...,xm, with one cleared square root per factor.
    zero=(0,)*(m+1)
    D={zero:1}
    for j in range(1,m+1):
        a,b,c=[{tuple(1+i*int(l==j) for l in range(m+1)):v
                for (i,k),v in W.items() if k==degree} for degree in (1,0,-1)]
        E=add({zero:1},b,-1)
        D=multiply(D,add(multiply(E,E),multiply(a,c),-4),n)
    U=add({zero:1},D,-1)
    assert all(i[0]>=1 for i in U)
    # Substitute x0*w for x0 and multiply by (1+w)^2/(4w).
    V={}
    for i,v in U.items():
        for j in range(3):
            e=i+(i[0]+j-1,)
            if max(e)<=n:
                V[e]=Q(v*comb(2,j),4)
    term={(0,)*(m+2):1}
    total=term
    for j in range(n):
        term=multiply(term,V,n)
        total=add(total,term)
    return [total.get((k,)*(m+2),0) for k in range(n+1)]


def main():
    O={(0,0):1}
    R=multiply(add(O,{(1,0):1}),add(O,{(0,1):1}))
    A=multiply(R,add(O,{(-1,-1):1}))
    B={(0,0):3,(1,0):-1,(0,1):-1,(-1,-1):-1}
    D=multiply(R,{(-1,-1):1,(-1,0):1,(0,-1):1})
    def G(k): return multiply({(1,0):1,(-1,0):k},{(0,1):1,(0,-1):1})
    rows=[(7,-8,2,A),(9,27,3,B),(10,9,3,add(A,O)),(11,-1,3,D),
          (12,32,4,add(G(1),O,4)),(17,72,6,add({(0,0):8},A,-1))]
    rows.extend((0,-16*k,0,G(k)) for k in (1,3,-2))
    for a,b,l,W in rows:
        assert test_orbit(a,b,l)
        assert not test_orbit(a,b,l+1)
        u=value(a,b,l,20)
        term=O
        for j in range(21):
            assert term.get((0,0),0)==u[j]
            term=multiply(term,W)
        power=[1,0,0,0]
        for m in range(1,4):
            power=[sum(power[i]*u[k-i] for i in range(k+1)) for k in range(4)]
            assert power==optimal(W,m,3)
    print('9 rows, 189 constant terms, 27 rational presentations through degree 3.')
    print('Rejected 9 changes of the accessory parameter.')


if __name__=='__main__':
    assert __debug__
    main()
