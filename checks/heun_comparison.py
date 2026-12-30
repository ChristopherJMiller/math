"""Finite diagnostics for M0042. Standard Python 3.11+, assertions on.
Use p=3, A=0, B=-1. Lift all length-five words. Test the two displaced
polynomial identities for k=1,2 through the fourth power of Y, the exponential
via its coefficients through 26 on all 81 length-four prefixes, and two
deeper nonconstant words with certified precision. No proof depends on these tests.
"""
from fractions import Fraction
from pathlib import Path
from hashlib import sha256

def val(x):
    if not x:
        return 10**9
    if x<0: x=-x
    e=0
    while x%3==0:
        x//=3
        e+=1
    return e

def words(depth):
    """Two-digit lifts by direct integer recurrence and factorial test."""
    out={():0}
    for i in range(depth):
        new={}
        L=3**i
        # v3((3*L)!)=(3*L-1)/2. V_L and V_{3L} tested simultaneously.
        for key,T in out.items():
            for delta in range(9):
                t=T+9**i*delta
                v,w=0,1
                for j in range(3*L):
                    v,w=w,t*w+j**4*v
                    if j+1==L:
                        l,rem=divmod(w,3**(L-1))
                        assert not rem
                if w%3**(3*L-1)==0:
                    newkey=key+(l%3,)
                    assert newkey not in new
                    new[newkey]=t
        assert len(new)==3**(i+1)
        out=new
    return out

def mul(a,b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(len(a))]

def shifted(t,k,d=4):
    """U_n(3^k Y) for n < 3^(k+1), entries kept modulo 3^k."""
    M=3**k
    one=[1]+[0]*d
    v,w=[0]*(d+1),one
    values=[one]
    inv=one
    power=1
    for j in range(3*M-1):
        term=[j,M]+[0]*(d-1)
        sq=mul(term,term)
        nextrow=[t*x+y for x,y in zip(w,mul(mul(sq,sq),v))]
        v,w=w,nextrow
        c=3**val(j+1)
        power*=c*c
        assert all(x%power==0 for x in w)
        # Invert the unit part of (j+1+M Y)^2 in the truncated series ring.
        t0=pow((j+1)//c,-1,M)
        part=[(l+1)*pow(-M//c,l)*pow(t0,l+2) % M for l in range(d+1)]
        inv=[x%M for x in mul(inv,part)]
        values.append([x%M for x in mul([x//power for x in w],inv)])
    return values

def displaced(t,k,offset,d=4):
    # right-hand shifted parameter uses a smaller displacement with
    # the same target modulus. Recompute over exact rationals.
    m=3**offset
    v,w=[0]*(d+1), [1]+[0]*d
    out=[w]
    for j in range(3*m-1):
        sq=mul([j,m]+[0]*(d-1),[j,m]+[0]*(d-1))
        x=[a*t+b for a,b in zip(w,mul(sq,v))]
        inv=[Fraction((i+1)*(-m)**i,(j+1)**(i+2)) for i in range(d+1)]
        v,w=w,mul(x,inv)
        out.append([r.numerator*pow(r.denominator,-1,3**k)%(3**k) for r in w])
    return out

def dwork(x,y,k):
    M=3**k
    # Full cross product of the polynomial truncations.
    diff=[[0]*len(x[0]) for _ in range(4*M)]
    for i,row in enumerate(x):
        for j,col in enumerate(y):
            sign=(3*j<M)-(i<M)
            if not sign: continue
            for l,c in enumerate(mul(row,col)):
                diff[i+3*j][l]+=sign*c
    return all(a%M==0 for row in diff for a in row)

def primitive(t,limit=26):
    # Logarithmic derivative 1/((1-z^2)F^2)-1. Exact rational coefficients.
    f=[Fraction(1)]
    for n in range(limit):
        f.append((t*f[n]+n*n*f[n-1])/(n+1)**2)
    sq=mul(f,f)
    h=[x-y for x,y in zip(sq,[0,0]+sq)]
    rho=[Fraction(1)]
    for i in range(1,limit+1):
        rho.append(-sum(h[j]*rho[i-j] for j in range(1,i+1)))
    for power in (1,3,9):
        g=[Fraction(1)]
        for i in range(1,limit+1):
            term=power*sum(g[i-j]*rho[j] for j in range(1,i+1))/i
            if term.denominator%3==0:
                yield False
                break
            g.append(term)
        else:
            yield True

if __name__=='__main__':
    assert __debug__
    print('Manuscript',sha256((Path(__file__).resolve().parents[1] / 'preprints/spectral-words-and-bounded-frobenius-matrices-for-a-heun-equation-2026-12-30/build/main.tex').read_bytes()).hexdigest())
    prefixes=words(4)
    extended=words(5)
    counts=[0,0,0]
    for w,t in prefixes.items():
        for i,result in enumerate(primitive(t)):
            assert result==(len(set(w[i:3]))==1), (w,t,i,result)
            counts[i]+=int(result)
    assert counts==[9,27,81]
    print('Mirror exponentials through degree 26, 81 representatives, counts:',counts)
    for k in (1,2):
        right={w:displaced(t,k,k-1) for w,t in prefixes.items()}
        neg=0
        for w,t in extended.items():
            x=shifted(t,k)
            assert dwork(x,right[w[1:]],k)
            neg+=int(not dwork(x,right[w[:-1]],k))
        assert neg>0
        print('Depth',k,': 243 displaced tests passed. Wrong shift rejected',neg,'times.')
    f=Fraction(3*185,1536)-Fraction(1,4)
    assert f==Fraction(57,512) and val(f.numerator)==1
    print('Sharp linear displacement coefficient',f)

    def lift(word):
        t=0
        for i,letter in enumerate(word):
            L=3**i
            options=[]
            for digit in range(9):
                value=t+9**i*digit
                v,w=0,1
                M=3**(3*L-1)
                for j in range(3*L):
                    v,w=w,(value*w+j**4*v)%M
                    if j+1==L:
                        u,rem=divmod(w,3**(L-1))
                        assert not rem
                if not w and u%3==letter:
                    options.append(value)
            assert len(options)==1
            t=options[0]
        return t
    # The full numerator requires k digits after k block steps,
    # and the denominator requires k digits after k-1. Eight and seven
    # symbols respectively more than suffice at k=4.
    for word in [(1,2,1,0,2,0,1,2),(0,2,1,2,1,0,0,2)]:
        v,w=lift(word),lift(word[1:])
        for k in (3,4):
            assert dwork(shifted(v,k),displaced(w,k,k-1),k)
        print('Two deeper checks through Y^4 passed for',word,'at',v,w)
