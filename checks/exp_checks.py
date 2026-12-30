"""At p=3, A=0, B=-1, test every length-four word in the split spectrum.
Check actual exponential coefficients at degree <=26 using Fractions.
The test reads the first three labels. Precisely 3 out of 27 triples should
give integrality through degree 26. Include all three choices of last digit.
"""
from fractions import Fraction
from itertools import product

def valuation(m):
    if not m:
        return 10**6
    e=0
    while m%3==0:
        e+=1
        m//=3
    return e

def residue(x):
    if x.denominator%3==0:
        return None
    return (x.numerator*pow(x.denominator,-1,3))%3

def coeffs(lam,limit):
    u=[Fraction(1)]
    for n in range(limit):
        u.append((lam*u[n]+n*n*u[n-1])/(n+1)**2)
    return u

def check_exp(values):
    e=[Fraction(1)]
    for j in range(1,27):
        # z E' = E (F-1).
        e.append(sum(e[j-i]*values[i] for i in range(1,j+1))/j)
        if residue(e[-1]) is None:
            return False
    return True

def main():
    paths={():0}
    for j in range(4):
        more={}
        for word,c in paths.items():
            for a in range(9):
                val=c+a*9**j
                u=coeffs(val,3**(j+1))
                if any(residue(x) is None for x in u):
                    continue
                key=tuple(residue(u[3**i]) for i in range(j+1))
                assert key not in more and key[:-1]==word
                more[key]=val
        assert set(more)==set(product(range(3),repeat=j+1))
        paths=more
    passed=[]
    failed=[]
    for key,c in paths.items():
        test=check_exp(coeffs(c,26))
        assert test==(len(set(key[:3]))==1), (key,c)
        (passed if test else failed).append(key)
    assert len(passed)==9 and len(failed)==72
    print('All 81 length-four words lifted, p=3, A=0, B=-1.')
    print('Exponential integral to degree 26 for 9 words and rejected for 72.')
    print('Three constant prefixes and all six one-symbol changes at the last place accepted.')

if __name__=='__main__':
    assert __debug__
    main()
