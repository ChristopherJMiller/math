"""Exact certificate for A Sub-Square-Root Counting Theorem for Confined Collatz Trajectories.

Run python3 -B confined_collatz.py with the companion CSV beside this file.
Only the standard library is needed. The CSV is compared after reconstruction.
Each schedule digit is 2*(label cap - 1) + (outgoing floor increment - 1).
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import pairwise, product
from pathlib import Path
import csv

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

LO, HI, WRAP = F(11,8), F(3,2), F(4,3)


def intervals(lo, hi, goal, scale=F(1), path='', visits=()):
    # On each open component the rotated value at time i is q*scale.
    i = len(path)
    assert i <= 12*goal
    cuts = sorted({lo,hi} | {x/scale for x in (WRAP,LO,HI) if lo < x/scale < hi})
    for a,b in pairwise(cuts):
        u = scale*(a+b)/2
        assert 1 < u < 2 and u not in (WRAP,LO,HI)
        hits = visits + ((i,) if i and LO < u < HI else ())
        if len(hits) == goal:
            yield a,b,path,hits
            continue
        h = 1 if u < WRAP else 2
        digit = 2*int(u < LO) + h-1
        yield from intervals(a,b,goal,scale*F(3,2**h),path+str(digit),hits)


def schedules():
    assert max(h[0] for a,b,w,h in intervals(F(1),F(2),1)) <= 12
    cells = []
    last = LO
    gaps = set()
    for a,b,w,hits in intervals(LO,HI,8):
        assert a == last and len(w) == hits[-1] and a < b
        last = b
        gaps.update(j-i for i,j in pairwise((0,)+hits))
        if cells and cells[-1][2] == w:
            cells[-1] = (cells[-1][0],b,w)
        else:
            cells.append((a,b,w))
    assert last == HI and gaps == {5,7,12} and len(cells) == len({w for a,b,w in cells}) == 17
    print('maximum wait <= 12, gaps', sorted(gaps), 'cells',len(cells))
    return cells


@cache
def choices(d,h,code):
    # code = 4*carry + two flags requiring a nonzero new digit in that slot.
    c,mask = divmod(code,4)
    options = [[],[],[]]
    for a in range(mask & 1,d+1):
        for b in range(mask >> 1,d+1):
            q,r = divmod(c + (4 >> a) - (4 >> b),3)
            flags = int(a==h) + 2*int(b==h)
            options[r].append(4*(2**h)*q + flags)
    return options


@cache
def step(d,h,state):
    out = Counter()
    # A common residue must be available for all three ordered pairs.
    for menu in zip(*(choices(d,h,c) for c in state)):
        for triple in product(*menu):
            # Permute whole pairs, keeping both flags. Translation by the
            # smallest carry preserves all later residue comparisons.
            a,b,c = sorted(triple)
            shift = a - a%4
            out[a-shift,b-shift,c-shift] += 1
    return tuple(out.items())


def moment(word):
    # h = 3 at the first column is a sentinel. No predecessor is required.
    ways = {(0,0,0):1}
    for i in reversed(range(len(word))):
        d = 1 + int(word[i])//2
        h = 1 + int(word[i-1])%2 if i else 3
        assert d <= h
        nxt = defaultdict(int)
        for state,weight in ways.items():
            for child,mult in step(d,h,state):
                nxt[child] += weight*mult
        ways = nxt
    return sum(ways.values())  # free final quotient


def direct(word):
    # Raw strict lists, no carry representation.
    seq = [(0,-1)]
    m = 0
    for ch in word:
        cap = 1 + int(ch)//2
        seq = [(3*z + (1 << v),v) for z,u in seq
               for v in range(m + 2 - cap, m + 3) if v > u]
        m += 1 + int(ch)%2
    mod = 3**len(word)
    freq = Counter((x-y)%mod for x,_ in seq for y,_ in seq)
    return sum(c**3 for c in freq.values())


def log2_bounds(x):
    # Track the mantissa by outward-rounded squaring. Each comparison with 2
    # determines the next bit of log2(x), with an assertion against ambiguity.
    x = F(x)
    assert x >= 1
    a,b = x.numerator,x.denominator
    result = (a//b).bit_length()-1
    b <<= result
    unit = 1<<240
    l,u = a*unit//b,-(-a*unit//b)
    for _ in range(84):
        l,u = l*l,u*u
        bit = int(l >= 2*unit*unit)
        assert bit == int(u >= 2*unit*unit)
        result = 2*result+bit
        denom = unit<<bit
        l,u = l//denom,-(-u//denom)
    return F(result,1<<84),F(result+1,1<<84)


def main():
    cells = schedules()
    short = {w[i:j] for a,b,w in cells for i in range(len(w))
             for j in range(i+1,min(len(w),i+8)+1)}
    assert all(direct(s) == moment(s) for s in sorted(short))
    print('direct modular histogram checks',len(short),'word 12',moment('12'))
    lower = upper = F(0)
    mass_lo = mass_hi = F(0)
    recovered = []
    for a,b,w in cells:
        count = moment(w)
        recovered.append([str(a), str(b), w, str(count)])
        p,q = log2_bounds(b/a)
        r,s = log2_bounds(count)
        lower += p*r
        upper += q*s
        mass_lo += p*len(w)
        mass_hi += q*len(w)
        print(a,b,w,count)
    assert mass_lo <= 8 <= mass_hi
    with Path(__file__).with_suffix(".csv").open(newline="") as f:
        rows = csv.reader(f)
        assert next(rows) == ["q_left", "q_right", "schedule", "moment"]
        assert list(rows) == recovered
    print("all 17 rows match, integrated packet length encloses 8")
    al,ah = log2_bounds(3)
    lo,hi = lower/(32*ah),upper/(32*al)
    assert F('0.49858189514821473977') < lo <= hi < F('0.49858189514821473978')
    print('outward bounds times 10^20',lo*10**20//1,-(-hi*10**20//1))
    factor = F(100001,100000)
    assert 6*factor < 4*al and factor*hi < F("0.498587") < F("0.4986")
    print('six blocks fit asymptotically, strict exponent margin verified')
    assert len(short) == 80 and moment('12') == 469
    print('PASS')


if __name__ == '__main__':
    main()
