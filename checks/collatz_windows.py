"""Exact replay of the finite illustration in M0029.

T^(d-1) x is in {1,2} iff the shortcut path has hit 1 by d, for d>=1.
Evaluate blocks from low residues and slopes and use prefix sums instead of a rolling window.
"""
from pathlib import Path
from array import array
from itertools import accumulate
import csv

def short(v):
    return (v >> 1) if not v&1 else ((v*3+1)>>1)

def make_table(k):
    table=[]
    for i in range(1<<k):
        y=i
        for _ in range(k):
            y=short(y)
        z=i+(1<<k)
        for _ in range(k):
            z=short(z)
        table.append((z-y,y))
    return table

step=13
bigs=make_table(step)
mask=(1<<step)-1
def outcome(i,tbl,small,rounds):
    u,v=tbl[i&((1<<small)-1)]
    i=(i>>small)*u+v
    for _ in range(rounds):
        u,v=bigs[i&mask]
        i=(i>>step)*u+v
    return int(1<=i<=2)

# Positive response at the first arrival and rejection immediately before.
assert outcome(3,make_table(4),4,0)==1
assert outcome(3,make_table(3),3,0)==0
assert outcome(0,make_table(3),3,0)==0
assert outcome(1,make_table(1),1,0)==outcome(2,make_table(1),1,0)==1

records=list(csv.DictReader((Path(__file__).parent/'collatz_windows.csv').open()))
assert [int(row['m']) for row in records]==list(range(1,13))
for row in records:
    m=int(row['m']); n=4**m; h=2**m; d=int(row['d'])
    assert n==int(row['K']) and h==int(row['H'])
    assert 4**d<=3**d*n*n and 4*4**d>3*3**d*n*n
    rounds,small=divmod(d-1,step)
    tbl=make_table(small)
    v=array('I',accumulate((outcome(i,tbl,small,rounds) for i in range(n+h-1)), initial=0))
    total=ties=less=more=0
    histogram=[0]*11
    for i in range(n):
        q=v[i+h]-v[i]
        total+=q
        if q<h//2: less+=1
        elif q>h//2: more+=1
        else: ties+=1
        histogram[q*10//h]+=1
    actual=[m,d,n,h,less,ties,more,v[n],total,*histogram]
    assert actual==list(map(int,row.values())), (actual,row)
    print('PASS',m,'origins',n,'window',h,'shortcut deadline',d,'strict majority',more,flush=True)
