"""Exact finite checks in the proof that a counterexample has >=8146 factors.
No external inputs. Run with Python 3.9 or later, assertions enabled.
"""
from math import isqrt, prod
from itertools import combinations
from hashlib import sha256
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

X = 321000
Y = 10**8
S = 10**15
PENALTY = S//125
C = 10**7

def make_graph(x):
    a = bytearray([1])*x
    a[:2] = bytes(2)
    for p in range(2, isqrt(x-1)+1):
        if a[p]:
            a[p*p::p] = bytes(1+(x-1-p*p)//p)
    return {p: tuple(q for q in range(2*p+1,x,2*p) if a[q])
            for p in range(3,x) if a[p]}

def maximize(edges, w):
    """Maximum weight of a normal subset, by exact exchange and branching."""
    assert edges.keys() == w.keys() and all(v>=0 for v in w.values())
    primes = sorted(w)
    best = -1
    argmax = []
    calls = 0
    def visit(i, forbidden, score, chosen):
        nonlocal best, argmax, calls
        calls += 1
        while i < len(primes):
            p = primes[i]
            i += 1
            if p in forbidden or not w[p]:
                continue
            if sum(w[q] for q in edges[p] if q not in forbidden) > w[p]:
                visit(i, forbidden.copy(), score, chosen.copy())
            chosen.append(p)
            score += w[p]
            forbidden.update(edges[p])
        if score > best:
            best, argmax = score, chosen
    visit(0, set(), 0, [])
    chosen = set(argmax)
    assert best == sum(w[p] for p in chosen)
    assert all(chosen.isdisjoint(edges[p]) for p in chosen)
    return best, argmax, calls

def controls():
    for x in (17,29,44):
        edges = make_graph(x)
        for weight in (lambda p: p**2, lambda p: x-p, lambda p: int(p%3==2)):
            w = {p:weight(p) for p in edges}
            direct = max(sum(w[p] for p in t)
                         for k in range(len(w)+1) for t in combinations(w,k)
                         if all((q-1)%p for p,q in combinations(t,2)))
            assert maximize(edges,w)[0] == direct
    assert 11 in edges[5] and 13 not in edges[5]
    # A weak-only and a shifted-only control.
    for n,ps,expected in [(30,[2,3,5],(True,False)),(561,[3,11,17],(False,True))]:
        assert prod(ps)==n
        assert (all((n//p-1)%p==0 for p in ps),
                all((n-1)%(p-1)==0 for p in ps))==expected

def main():
    controls()
    edges=make_graph(X)
    base={p:(S*X+p-1)//p-S for p in edges}
    b,G,nb=maximize(edges,base)
    g=prod(G)
    delta=sum(g//p for p in G)-g
    assert len(G)==8133 and 10**40721<g<10**40722 and -g<delta<0
    # Rebuild a rational continued fraction by integer Euclidean division.
    a,t=g,-delta
    largest=length=0
    while t:
        q,r=divmod(a,t)
        a,t=t,r
        largest=max(largest,q)
        length+=1
    assert a==1 and 4*(largest+1)<C
    R=set(G)
    adj={p:max(0,v-PENALTY*(p in R)) for p,v in base.items()}
    b2,_,na=maximize(edges,adj)
    loss=S-X*S//Y
    assert X*S%Y==0 and S%125==0
    k1=X-b//S
    k2=2*X-b//S
    assert k1==8135 and k2>8145
    assert (8138*S+b-X*S-1)//loss==3
    cases=[]
    for h in range(4):
        s=(8138*S+b2+len(G)*PENALTY-X*S-h*loss-1)//PENALTY
        assert s>=0
        v=6*s
        z=[v+8*(8138-len(G)+s-h)]
        for _ in range(h):
            z.append(3*z[-1]+8)
        final=7+z[-1]+2*v
        assert final<=40721
        cases.append(dict(h=h,missing_max=s,v=v,z=z,contradiction_exponent=final))
    print(json.dumps(dict(X=X,Y=Y,S=S,C=C,penalty=PENALTY,vertices=len(edges),
        edges=sum(map(len,edges.values())),base_max=b,adjusted_max=b2,
        search_calls=[nb,na],k_mass_gt_one=k1,k_mass_gt_two=k2,
        reference_size=len(G),reference_last=G[-1],
        reference_sha256=sha256(str(G).encode('ascii')).hexdigest(),
        reference_digits=40722,cf_length=length,max_partial_quotient=largest,
        branches=cases,k_full_min=8146),indent=2))

if __name__=='__main__':
    main()
