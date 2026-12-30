"""Exact finite checks for the two displayed rational functions.

Use Python 3.11+ with assertions enabled. Check m=0,...,40 and a=2,4.
One method computes the requested coefficients in the denominator expansion.
The other iterates the defining hypergeometric coefficient ratio at 27t.
The controls change the even section or the argument, and must disagree.
These checks do not verify optimality or the general theorem.
"""
from fractions import Fraction as Q
from math import comb


def direct(a, m, shift=0):
    # After extracting x^m and y^m in G, find the z^(2m+shift) term of
    # 3*binom(2m,m)*(1+z)^(2-a-3m) / (3+3z+z^2)^(2m+1).
    n = 2*m+shift
    poly = [1]
    for factor in [[1,1]]*(a+3*m-2) + [[3,3,1]]*(2*m+1):
        row = [0]*min(len(poly)+len(factor)-1, n+1)
        for i,x in enumerate(poly):
            for j,y in enumerate(factor):
                if i+j<=n:
                    row[i+j]+=x*y
        poly = row
    inv = [Q(3*comb(2*m,m),poly[0])]
    for j in range(1,n+1):
        inv.append(-sum(poly[i]*inv[j-i] for i in range(1,min(len(poly),j+1)))/poly[0])
    return inv[n]


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    for a in [2,4]:
        term=Q(1)
        for m in range(41):
            actual=direct(a,m)
            assert actual==term,(a,m,actual,term)
            term*=Q(27, (m+1)**2)*Q(3,3*m+a)
            for j in range(3):
                term*=Q(9*m+a+3*j,9)
        assert direct(a,1,1)!=direct(a,1)
        assert direct(a,1)!=direct(a,1)/27
        print("a =",a,"matched all 41 coefficients. Linear term",direct(a,1))
    print("PASS for 82 exact comparisons and 4 negative controls")


if __name__=='__main__':
    main()
