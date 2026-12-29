"""Exact finite checks for Frobenius lifting between unequal cyclotomic thickenings.

For each Table 1 row compute the exponent, check the canonical substitution
at the stated minimum, and detect a nonzero obstruction one step below.
For the latter, every term of minimum valuation must occur in top degree,
where the correction unit is one modulo p. The general proofs are in the paper.
At two compare binomial sums with direct polynomial division and enumerate
small lifts. Read Table 1 and check the three panels in Figure 1 against
independent local elimination. Run with Python 3.11+ and assertions enabled.
"""
from decimal import Decimal
from functools import cache
from pathlib import Path
import re
from itertools import product
from math import comb

# Columns p, gap, a, b, E, sigma from Table 1.
EXAMPLES = (
    (3, 1, 169, 243, 323, 324),
    (3, -1, 71, 76, 108, 107),
    (3, 2, 4387, 19683, 21868, 21870),
    (3, -2, 13283, 531370, 538001, 537999),
    (5, 1, 62521, 78125, 93749, 93750),
    (5, -1, 12597, 15606, 18750, 18749),
)


def vp(n,p):
    if n == 0:
        return float("inf")
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def length(a,b,c):
    if not a or not b: return 0
    p=3; modulus=3**c
    # Matrix for multiplication by (z+3)^b mod z^a.
    matrix=[[comb(b,i-j)*pow(3,b-i+j,modulus)%modulus if 0<=i-j<=b else 0
             for j in range(a)] for i in range(a)]
    total=0
    for k in range(a):
        r,i,j=min((vp(matrix[i][j],p),i,j) for i in range(k,a) for j in range(k,a))
        if r>=c: return total+c*(a-k)
        total+=r
        for row in matrix: row[k],row[j]=row[j],row[k]
        matrix[k],matrix[i]=matrix[i],matrix[k]
        unit=pow(matrix[k][k]//p**r,-1,modulus)
        for i in range(k+1,a):
            z=matrix[i][k]//p**r*unit%modulus
            if z:
                for j in range(k,a):
                    matrix[i][j]=(matrix[i][j]-z*matrix[k][j])%modulus
                assert matrix[i][k]==0
    return total


def figure(tex):
    snippets=tex.split(r'\begin{scope}')[1:]; assert len(snippets)==3
    for c,snippet in enumerate(snippets,2):
        xy=re.findall(r'\\fill\[teal\] \(([0-9.]+),([0-9.]+)\)',snippet)
        dark={(27-int(Decimal(y)/Decimal('.151')),1+int(Decimal(x)/Decimal('.151'))) for x,y in xy}
        q=[[length(a,b,c) for b in range(28)] for a in range(28)]
        expected=set()
        for a in range(1,28):
            for b in range(1,28):
                diff=q[a][b]-q[a-1][b]-q[a][b-1]+q[a-1][b-1]
                assert diff in (0,1)
                if diff: expected.add((a,b))
        assert expected==dark and len(dark)==len(xy)==27*c
        print('precision, dark cells, total length', c,len(dark),q[27][27])


def fact_val(n, p):
    v = 0
    while n:
        n //= p
        v += n
    return v


def choose_val(n, j, p):
    assert 0 <= j <= n
    return fact_val(n, p)-fact_val(j, p)-fact_val(n-j, p)


@cache
def prefix(p, digits):
    modulus = p**digits
    out = [1]
    for u in range(1, modulus+1):
        out.append(out[-1] if u % p == 0 else out[-1]*u % modulus)
    return out


def fact_unit(n, p, digits):
    modulus = p**digits
    table = prefix(p, digits)
    x = 1
    while n:
        blocks, tail = divmod(n, modulus)
        x = x*pow(table[-1], blocks, modulus)*table[tail] % modulus
        n //= p
    return x


def choose_unit(n, j, p, digits):
    m = p**digits
    den = fact_unit(j, p, digits)*fact_unit(n-j, p, digits)
    return fact_unit(n, p, digits)*pow(den, -1, m) % m


def check_residues(p, a, b, E, sigma):
    """All potentially nonintegral terms, without a preselected cancellation."""
    d, rem = divmod(a-1, p-1)
    assert rem == 0 and b < sigma <= b+d
    # The bound j-v <= j makes every term below E-b harmless.
    assert E >= b
    assert max(j-choose_val(b+j-1, j, p) for j in range(E-b, d+1)) == E-b
    for s in (sigma, sigma-1):
        terms = []
        # At index n=j+p*i a term before W^{-i} has valuation >=s-b-n+(p-1)i.
        for n in range(s-b+1, d+1):
            order = n-s+b
            total = 0
            for i in range(min((order-1)//(p-1), n//p, s)+1):
                j = n-p*i
                v = (p-1)*i-order + choose_val(s, i, p) + choose_val(b+j-1, j, p)
                if v >= 0:
                    continue
                x = (-1)**j * choose_unit(s, i, p, -v) * choose_unit(b+j-1, j, p, -v)
                total += x*p**(order+v)
                terms.append((v, n, i, x % p))
            if s == sigma:
                assert total % p**order == 0
        if s == sigma-1:
            worst = min(t[0] for t in terms)
            bad = [t for t in terms if t[0] == worst]
            assert worst < 0 and all(t[1] == d for t in bad)
            unit_sum = sum(t[3] for t in bad) % p
            assert unit_sum != 0
            return worst, [t[2] for t in bad], unit_sum


def signed(p, gap):
    m = abs(gap)
    if gap > 0:
        f = 0
        while p**(f+1) <= p*m:
            f += 1
        h = p**(p*m+f)
        d = h+p*m
        b = h*p**m
        s = b+h
        c = None
    else:
        I = p**(m-1)
        P = p*I
        h = p**((p-1)*I+m)
        s = (p**(2*I-m)+1)*h-I
        base = comb(s, I) % P
        # Exhaust every residue instead of lifting the solution digit by digit.
        c, = [u for u in range(P) if comb((u+1)*P-1, P)*base % P == 1]
        assert c % p and (m != 1 or c == p-1)
        d = h+(c+1)*P-1
        b = s+I+P-d
    return (p, (p-1)*d+1, b, s-gap, s), c


MODELS = [(1,1),(1,3),(0,1),(0,-1),(0,5),(0,-5)]

def arithmetic(a,b,d,c,u):
    A,B,L = a-1,b-1,a+b-2-d
    for k in range(min(A,L)+1):
        S = 0
        for j in range(min(d,L-k,A-k)+1):
            S += 2**j*comb(d,j)*u**(d-j)*sum(
                (-1)**(A-k-j-i)*comb(j,i)*c**(j-i)*comb(A+B-k-j-i,B)
                for i in range(min(j,A-k-j)+1))
        if S % (2**(L+1-k)): return False
    return True

def multiply(a,f,g):
    z=[0]*a
    for i,x in enumerate(f[:a]):
        for j,y in enumerate(g[:a-i]):
            z[i+j]+=x*y
    return z

def divide(a,b,f):
    f=f[:a]+[0]*max(0,a-len(f))
    for i in range(a):
        z,r=divmod(f[i],2**b)
        if r: return False
        for j in range(1,min(a-i,b+1)):
            f[i+j]-=z*comb(b,j)*2**(b-j)
    return True

def direct(a,b,d,c,u):
    f=[1]
    for _ in range(d):
        f=multiply(a,f,[2*u,2*c,1])
    return divide(a,b,f)

def check_two():
    n=0
    for a in range(1,15):
        for b in range(1,15):
            for d in range(max(a,b),a+b):
                answers=[]
                for c,u in MODELS:
                    expected=direct(a,b,d,c,u)
                    assert expected==arithmetic(a,b,d,c,u)
                    answers.append(expected)
                    n+=1
                assert answers[0]==answers[1]
                assert answers[2]==answers[4]
                assert answers[3]==answers[5]
                for c,u in product(range(-2,4),range(-5,6,2)):
                    parity=c%2
                    unew=u+(parity-c*c)//2
                    model=0 if parity else (2 if unew%4==1 else 3)
                    assert direct(a,b,d,c,u)==answers[model]
    print(n,'direct binomial checks and',n*6,'normalization checks passed')
    # Check the lift equivalence independently for tiny targets.
    # Every F=y²+2V has a representative with 0<=V_i<2^(a+b-2-i)
    # because y^i * 2^(a+b-1-i)=0.
    m=0
    for a,b in product(range(1,4),repeat=2):
        for r,s in product(range(a,a+b),range(b,a+b)):
            expected=any(arithmetic(a,b,max(r,s),c,u) for c,u in [(1,1),(0,1),(0,-1)])
            actual=False
            for V in product(*(range(2**(a+b-2-i)) for i in range(a))):
                F=[2*x for x in V]
                if a>2: F[2]+=1
                G=F.copy()
                G[0]+=2
                fr,gs=[1],[1]
                for _ in range(r): fr=multiply(a,fr,F)
                for _ in range(s): gs=multiply(a,gs,G)
                if divide(a,b,fr) and divide(a,b,gs):
                    actual=True
                    break
            assert expected==actual
            m+=1
    print(m,'tiny source-target lift equivalences passed')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    paper = Path(__file__).resolve().parents[1]/"preprints"/"frobenius-lifting-between-unequal-cyclotomic-thickenings-2026-12-29"/"build"/"main.tex"
    tex = paper.read_text()
    table = tex.split(r"\begin{tabular}{rrrrrr}",1)[1].split(r"\end{tabular}",1)[0]
    rows = [tuple(map(int, row.split("&"))) for row in
            re.findall(r"^\s*([\d &-]+)\\\\", table, re.MULTILINE)]
    assert rows == list(EXAMPLES)
    for p, gap, a, b, exponent, sigma in EXAMPLES:
        params, _ = signed(p, gap)
        assert params == (p, a, b, exponent, sigma)
        worst, indices, unit = check_residues(*params)
        print(f"p={p}, gap={gap}, E={exponent}, sigma={sigma}, "
              f"obstruction at sigma-1: v={worst}, indices={indices}, residue={unit}")
    check_two()
    figure(tex)
