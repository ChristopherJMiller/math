"""Direct integral recurrence checks, independent of all block updates.

Domain in O=Z_3[i]. The two given 14-digit parameters encode length-seven
prefixes of shifted itineraries at A=3+i, B=4. Verify those prefixes directly,
then test s=0..3 at m=1,2,4,5,7,8. Retain controls showing that omitting sigma
or deleting a different symbol changes the answer. Also check the sharpness
example at all s from 0 through 8. Integer arithmetic only.
"""
from math import comb

def v3(n):
    assert n
    k=0
    while n%3==0:
        n//=3
        k+=1
    return k

def pairvals(lam, bound, keep):
    a,b=lam
    # Evaluate V_n directly in Gaussian integers, with no block updates.
    x=y=v=0
    u=1
    part=den=1
    result={0:(1,0)}
    for j in range(bound):
        k=j*(j+1)
        x,y,u,v = u,v,(3*k+a)*u-(k+b)*v-4*j**4*x,(k+b)*u+(3*k+a)*v-4*j**4*y
        i=j+1
        div=3**v3(i)
        part*=div**2
        den*=(i//div)**2
        if i in keep:
            assert u%part==v%part==0
            mod=3**(14-2*max(k for k in range(8) if 3**k<=i))
            inv=pow(den,-1,mod)
            result[i]=((u//part)*inv%mod,(v//part)*inv%mod)
    return result

def reduce(pair,q,twist=False):
    return pair[0]%q,(-pair[1] if twist else pair[1])%q

def test_shift():
    zero,c,d=(0,0),(1,-1),(-1,-1)
    labels=(zero,c,d,c,zero,d,zero,c)
    ms=(1,2,4,5,7,8)
    keep={3**j for j in range(1,8)} | {m*3**j for m in ms for j in range(5)}
    x,y=[pairvals(lam,3**7,keep) for lam in [(5886,182787),(1974565,1596848)]]
    for values,word in [(x,labels[:7]),(y,labels[1:])]:
        for j,label in enumerate(word):
            assert reduce(values[3**j],3,twist=bool(j%2))==reduce(label,3)
    # 3^7 evaluated to check integrality only. For s<=3 both sides
    # at the compared indices have at least 4 digits of precision.
    wrong=0
    for s in range(4):
        q=3**(s+1)
        for m in ms:
            left=reduce(x[m*q],q)
            right=reduce(y[m*q//3],q)
            assert left==reduce(right,q,twist=True)
            wrong+=int(left!=right)
            if (s,m)==(3,5):
                assert left==(49,29) and right==(49,52)
                print('Left and untwisted right at s=3, m=5 mod 81:',left,right)
    assert wrong>0 and reduce(x[3],3)!=reduce(x[1],3,True)
    print('Two spectral prefixes checked. 24 shifted congruences passed.')
    print('Negative control failed as expected without Frobenius in',wrong,'cases.')

def test_sharp():
    # u(2k) = binom(2k,k)^2 / 16^k at A=lambda=0, B=-1.
    for s in range(9):
        k=3**s
        q=3**(s+2)
        def term(i):
            return comb(2*i,i)**2*pow(16,-i,q)%q
        deficit=term(3*k)-term(k)
        assert deficit and v3(deficit)==s+1
    print('s=0..8 sharpness passed. The stronger modulus failed in all 9 cases.')

if __name__=='__main__':
    assert __debug__
    test_shift()
    test_sharp()
