"""Exact height example. Verify first failure at index 2^(2k-3), k=3,...,8.
At k=3,...,8 the predicted failure is within 8192, so this is a finite test.
"""
def first_failure(a,b,t,limit):
    # For V_n use one common modulus 2^(2limit+1).
    cap=(1<<(2*limit+1))-1
    terms=(0,1)
    for n in range(1,limit+1):
        old,cur=terms
        j=n-1
        v=((a*n*j+t)*cur-b*j**4*old)&cap
        if v and (v&-v).bit_length()-1 < 2*(n-bin(n).count('1')):
            return n
        terms=cur,v
    return None

if __name__=='__main__':
    assert __debug__
    assert first_failure(11,-1,3,512) is None
    assert first_failure(0,8,0,8)==8
    for k in range(3,9):
        L=1<<(2*k-3)
        n=first_failure(11,(1<<k)-1,3,L)
        assert n==L
        print('k =', k, 'first nonintegral dyadic coefficient at index', n)
