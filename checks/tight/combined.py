"""Averaged CRT comparisons. All final comparisons are integer inequalities."""
from check import S, CUTOFF, TAIL, ceil, cf, logbounds, make_graph, subset, prod, gcd, maximize

CUTS=(315000,318000,321000,324000,327000)

def run():
    edges=make_graph(CUTOFF)
    data=[]
    for cut in CUTS:
        G,b,L=subset(edges,cut)
        g=prod(G)
        assert gcd(g,L)==1 and prod(b.values())==L
        delta=sum(g//p for p in G)-g
        assert 0<abs(delta)<g
        J=g*L
        c=pow(delta,-1,g)
        c+=g*((pow(g,-1,L)-c)*pow(g,-1,L)%L)
        assert 0<c<J and (c*delta-1)%g==0 and (c*g-1)%L==0
        u=cf(g,abs(delta));v=cf(J,c)
        assert 4*(max(u[1],v[1])+1)<10**9
        gl,gu=logbounds(g)
        ll,lu=logbounds(L)
        print('cut',cut,'count',len(G),'Euclid',u,v,'log bounds',gl,gu,ll,lu,flush=True)
        data.append((G,{p:logbounds(b[p])[0] for p in G},gl,gu,ll,lu))

    lp={p:logbounds(p) for p in edges}
    n=len(CUTS)
    # Field order: number removed, x, twice rho, twice a, twice d, twice z, e
    for r,x,rho2,a2,d2,z2,e in [
            (0,335873,600,0,8,0,89000),
            (3,321500,27*221,27,29,3,61)]:
        if r:
            assert 221*(CUTOFF-x)>=6*CUTOFF and 221*x<10**220
        weights={}
        for p in edges:
            f=sum(-d2*lp[p][0]-4*lb[p] if p in G else a2*lp[p][1]
                  for G,lb,*_ in data)
            weights[p]=max(0,ceil(n*rho2*x*S,p)-n*rho2*S+f)
        mx,winner,nodes=maximize(edges,weights)
        excess=mx+n*rho2*(8146-r-x)*S+ceil(n*rho2*x*r*S,TAIL)
        gap=sum(2*(2*gl+ll-9*S-e*S)-(d2+z2)*gu-4*lu
                for G,lb,gl,gu,ll,lu in data)-excess
        print('r',r,'max',mx,'calls',nodes,'optimum count',len(winner),
              'gap scaled by',2*n*S,':',gap,flush=True)
        assert gap>0

if __name__=='__main__':run()
