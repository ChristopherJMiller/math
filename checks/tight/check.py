"""Exact simultaneous CRT and weight checks for the small factor-count cases."""
from math import prod, lcm, gcd
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from factor_certificate import make_graph,maximize
if not __debug__:raise RuntimeError("assertions required")
S=10**15
CUTOFF=350000
X0=321000
TAIL=10**8
A=(10**100000).bit_length()
def ceil(n,d):return -((-n)//d)
def logbounds(p):
    b=1 if p>CUTOFF else 1024
    r=(p**b).bit_length()
    return ((r-1)*100000*S//(A*b),ceil(r*100000*S,(A-1)*b))
def cf(n,r):
    assert 0<r<n
    mx=count=0
    while r:
        q,a=divmod(n,r)
        mx=max(q,mx)
        n,r=r,a
        count+=1
    assert n==1
    return count,mx
def subset(E,x):
    excluded={3}
    V=set()
    b={}
    last=1
    for p in E:
        if p>=x: break
        if p in excluded:continue
        excluded.update(E[p])
        U=lcm(last,p-1); b[p]=U//last
        last=U;V.add(p)
    return V,b,last
def run():
    edges=make_graph(CUTOFF)
    G,b,L=subset(edges,X0)
    g=prod(G)
    assert len(G)==8133 and gcd(g,L)==1 and prod(b.values())==L
    delta=sum(g//p for p in G)-g
    J=g*L
    c=pow(delta,-1,g)
    c+=g*((pow(g,-1,L)-c)*pow(g,-1,L)%L)
    assert 0<c<J and (c*delta-1)%g==0 and (c*g-1)%L==0
    c0=cf(g,-delta);c1=cf(J,c)
    assert 4*(c0[1]+1)<10**7 and 4*(c1[1]+1)<10**8
    gu,lu=logbounds(g)[1],logbounds(L)[1]
    gl,ll=logbounds(g)[0],logbounds(L)[0]
    print('reference',len(G),gl,gu,ll,lu,'scale',S,flush=True)
    print('euclid',c0,c1,flush=True)
    lp={p:logbounds(p) for p in edges}
    lb={p:logbounds(b[p])[0] for p in G}
    for r,x,t,a2,B2,z2,goal in [
            (-1,334000,312,0,8,0,88000),
            (0,321400,4801,2,6,2,4800),
            (1,321450,2201,3,5,3,2200),
            (2,321650,751,9,11,3,750)]:
        # Twice coefficients make all operations integral.
        rho2=2*t if r==-1 else a2*t
        k=8146-max(r,0)
        if r>=0:
            assert (t*(CUTOFF-x))>=6*CUTOFF
            assert t*x<10**goal
        w={p:max(0,ceil(rho2*x*S,p)-rho2*S+
                  ((-B2*lp[p][0]-4*lb[p]) if p in G else a2*lp[p][1]))
           for p in edges}
        mx,winner,nodes=maximize(edges,w)
        excess=mx+rho2*(k-x)*S+ceil(rho2*x*max(0,r)*S,TAIL)
        lower=2*(2*gl+ll-8*S)-B2*gu-4*lu-excess-z2*gu
        if r==1:lower-=2*S
        if r==2:lower-=26*S
        print('case',r,'x',x,'price2',rho2,'max',mx,'calls',nodes,
              'winner_size',len(winner),'margin_x2_scaled',lower-(2*goal*S if r<0 else 0),flush=True)
        if r==-1: assert lower>2*goal*S
        else: assert lower>0
if __name__=='__main__':run()
