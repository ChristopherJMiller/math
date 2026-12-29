"""Finite checks for shifted cofactor sums. These do not verify the external height bound.

The Fourier example uses independently chosen parameters at a small scale.
Run with Python 3.11 or later and assertions enabled.
"""

from collections import Counter, deque
from itertools import combinations, product
from math import gcd, isqrt, prod, factorial
from fractions import Fraction
from itertools import permutations


def subgroup_means():
    minima = []
    for d in range(2, 241):
        distance_sum = sum(min(a, d - a)**2 for a in range(d))
        assert 12 * distance_sum == d * (d**2 + (-1 if d % 2 else 2))
        assert 27 * distance_sum >= 2 * d**3
        if 27 * distance_sum == 2 * d**3:
            minima.append(d)
    assert minima == [3]
    print("subgroup orders 2..240, minimum mean 2/27 only at", minima)


def packing(b, units, copies):
    # t=1. Use repeated unit labels to make long geodesics in proper subgroups.
    s = copies * len(units)
    assert s % 100 == 0 and all(gcd(a, b) == 1 for a in units)
    V = s // 100
    D = [copies * sum(min((u*a) % b, (-u*a) % b)**2 for a in units)
         for u in range(b)]
    ball = {u for u in range(b) if D[u] <= V*b*b}
    for d in range(2, b+1):
        if b % d == 0:
            assert not set(range(0, b, b//d)) <= ball
    nontrivial = []
    for j in range(1, V+1):
        A = {u for u in range(b) if D[u] <= j*b*b}
        if A == {0}:
            continue
        r = isqrt(V // j)
        reached = {0}
        for _ in range(r):
            reached = {(u+a) % b for u in reached for a in A}
        assert reached <= ball
        K = set(range(0, b, gcd(b, *A)))
        assert K - reached
        # Construct a shortest word by breadth-first search in <A>.
        frontier, parent = deque([0]), {0: None}
        while frontier:
            u = frontier.popleft()
            if u not in reached:
                break
            for a in A:
                v = (u+a) % b
                if v not in parent:
                    frontier.append(v)
                    parent[v] = u
        path = []
        while u is not None:
            path.append(u)
            u = parent[u]
        path.reverse()
        assert len(path) == r+2
        union = set()
        for origin in path[:r:3]:
            shift = {(origin+a) % b for a in A}
            assert shift <= reached and not shift & union
            union.update(shift)
        assert r*len(A) <= 3*len(union) <= 3*len(ball)
        if len(K) < b and r >= 3:
            nontrivial.append((r, len(K)))
    assert nontrivial
    print("packing b", b, "levels", V, "proper subgroup with r>=3",
          len(nontrivial), "max (r,order)", max(nontrivial))


def primes(top):
    return [p for p in range(2, top+1) if all(p % d for d in range(2, isqrt(p)+1))]


def signed_words(N, pool, qs):
    # t=2. Enumerate all 4-step words using integer numerators from distinct
    # denominators. Independently get the modular return count by correlating
    # the two-step signed walk with itself.
    s = len(pool)
    letters = [(p, e) for p in pool for e in (-1, 1)]
    nums = Counter()
    for word in product(letters, repeat=4):
        denom = prod({p for p, _ in word})
        z = sum(e*(denom//p) for p, e in word)
        assert sum(e*(N//p) for p, e in word) == (N//denom)*z
        assert abs(z) <= 4 * max(pool)**4
        if not z:
            for p, _ in word:
                assert sum(e for q,e in word if q == p) == 0
        nums[z] += 1
    total = len(letters)**4
    assert sum(nums.values()) == total
    assert nums[0] == 6*s + 24*s*(s-1)//2
    assert nums[0] * s*s <= total * 16
    steps = [e*(N//p) for p,e in letters]
    pairs = [u+v for u in steps for v in steps]
    moduli = qs + [q*q for q in qs] + [q*r for q,r in combinations(qs,2)]
    returns = {}
    for b in moduli:
        assert gcd(N, b) == 1
        dist = Counter(x % b for x in pairs)
        returns[b] = sum(n*n for n in dist.values())
        assert returns[b] == sum(n for z,n in nums.items() if z % b == 0)
    assert all(returns[q*q] <= returns[q] for q in qs)
    max_hits = max(sum(z % q == 0 for q in qs) for z in nums if z)
    assert min(qs)**max_hits <= 4 * max(pool)**4
    single = sum(returns[q] for q in qs)
    double = sum(returns[q*r] for q in qs for r in qs if q != r)
    assert single <= len(qs)*nums[0] + max_hits*(total-nums[0])
    assert double <= len(qs)*(len(qs)-1)*nums[0] + max_hits*(max_hits-1)*(total-nums[0])
    print("signed words", total, "zero", nums[0], "moduli", len(moduli),
          "max distinct hits on nonzero", max_hits)
    print("sum of returns, single and ordered pair, denominator", total, single, double)


def selection(h, N, pool, Q, qs):
    vals = [-1]
    for p in pool:
        vals += [x + N//p for x in vals]
    S = len(vals)
    assert len(set(vals)) == S and min(vals[1:]) > 0
    # The bits encode the subset indices in vals, including index 0 for empty.
    def event(b):
        return sum(1 << i for i,w in enumerate(vals) if w % b == 0)
    E = [event(q) for q in qs]
    B = [event(q*q) for q in qs]
    n = len(qs)
    nsets = 1 << n
    for e,b in zip(E,B):
        assert not (b & ~e) and not (e & 1)
        assert 2*Q*(e ^ b).bit_count() >= S
    overlaps = [[(E[i] & E[j]).bit_count() if i != j else 0
                 for j in range(n)] for i in range(n)]
    for i,j in combinations(range(n),2):
        assert E[i] & E[j] == event(qs[i]*qs[j])
    # With alpha=1/h^3 the common denominator is A^n.
    A = h**3
    total_weight = discards = sampled = 0
    best = 0
    for mask in range(nsets):
        selected = [i for i in range(n) if (mask >> i) & 1]
        retained = [i for i in selected if 4*Q*sum(overlaps[i][j] for j in selected) < S]
        best = max(best, len(retained))
        weight = (A-1)**(n-len(selected))
        total_weight += weight
        sampled += weight*len(selected)
        discards += weight*(len(selected)-len(retained))
        counts = []
        for i in retained:
            witnesses = E[i] ^ B[i]
            for j in retained:
                if i != j:
                    witnesses &= ~E[j]
            assert 4*Q*witnesses.bit_count() > S
            counts.append(witnesses.bit_count())
        if mask == nsets-1:
            print("all selected, removed", [qs[i] for i in selected if i not in retained])
            print("retained q and witness counts", [(qs[i],c) for i,c in zip(retained,counts)])
            assert len(retained) < n
    assert total_weight == A**n and sampled == n*A**(n-1)
    assert discards*S <= 4*Q*sum(map(sum, overlaps))*A**(n-2)
    assert 0 < 2*discards < sampled
    print("subsets", S, "square hits", sum(b.bit_count() for b in B),
          "prime selections", nsets, "best retained", best)


def squarefree_part(n):
    result = 1
    p = 2
    while p*p <= n:
        while n % (p*p) == 0:
            n //= p*p
        if n % p == 0:
            result *= p
            n //= p
        p += 1
    return result * n


def outside(n, N):
    while (g := gcd(n, N*(N-1))) > 1:
        n //= g
    return n


def curves_and_determinant(N):
    pool = [2, 3, 5, 7]
    P = prod(pool)
    assert N % P == 0
    w = [sum(N//p for i,p in enumerate(pool) if mask >> i & 1) for mask in range(16)]
    values = [abs(x-1) for x in w]
    parts = [squarefree_part(outside(v, N)) for v in values]
    forms = []
    for mask in range(1, 16):
        T = [p for i,p in enumerate(pool) if mask >> i & 1]
        d = prod(T)
        D = sum(d//p for p in T)
        assert gcd(d, D) == 1 and D*N-d == d*values[mask]
        forms.append((d, D, squarefree_part(D*N-d), parts[mask]))
    assert len({Fraction(d,D) for d,D,_,_ in forms}) == 15
    count = 0
    for five in combinations(forms, 5):
        c = 1
        for _,_,part,_ in five:
            c = c * part // gcd(c,part)**2
        assert prod(pi*d*abs(D-d) for d,D,_,pi in five) % c == 0
        coeff = [c]
        for d,D,_,_ in five:
            coeff = [D*a-d*b for a,b in zip([0]+coeff, coeff+[0])]
        value = sum(a*N**i for i,a in enumerate(coeff))
        assert value > 0 and isqrt(value)**2 == value
        assert max(map(abs,coeff)) <= prod(v[3] for v in five)*P**15*5**10
        count += 1

    # In the square-class group the product modulo squares is symmetric difference.
    span = {1}
    b = 1
    for pi,v in zip(parts,values):
        if pi not in span:
            span |= {x*pi//gcd(x,pi)**2 for x in span}
            b *= v
    assert all(b % pi == 0 for pi in parts)
    det = Fraction(0)
    for perm in permutations(range(4)):
        inv = sum(perm[i] > perm[j] for i,j in combinations(range(4),2))
        det += (-1)**inv * prod(Fraction(b,1-w[i]-w[4*j]) for i,j in enumerate(perm))
    C = prod(v//pi for v,pi in zip(values,parts))
    Z = abs(det)*C
    assert Z and Z.denominator == 1 and Z % ((N//P)**12) == 0
    assert Z <= factorial(4)*b**4*C
    vand = prod(abs(w[i*m]-w[j*m]) for m in [1,4] for i,j in combinations(range(4),2))
    assert Z*prod(parts) == b**4*vand
    print("N", N, "quintics", count, "parity rank", len(span).bit_length()-1)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for N in (210, 420, 210*11, 210*11**2):
        curves_and_determinant(N)
    subgroup_means()
    packing(600, [1,401], 5000)
    packing(343, [1+49*k for k in range(7)], 1400)
    packing(225, [1,76,151], 3300)
    h, Q = 24, 157
    ps = primes(Q)
    N = prod(ps[:h])*17**2
    M = N-1
    pool = ps[h//2:h]
    qs = [q for q in ps if Q <= 64*q and N*M % q]
    assert len(qs) == 13
    print("N", N, "M=N-1", "pool", pool)
    signed_words(N,pool,qs)
    selection(h,N,pool,Q,qs)


if __name__ == "__main__":
    main()
