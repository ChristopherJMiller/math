#!/usr/bin/env python3
"""Exact finite arithmetic checks for M0041. Run from checks/."""
from collections import Counter
from hashlib import sha256
from itertools import accumulate, combinations
from math import comb, factorial as fac, prod
from pathlib import Path
import platform

CAP = 192
counts = Counter()


def require(test, *where):
    if not test:
        raise ArithmeticError(where)


def v(x, p):
    require(x != 0, "zero passed to finite valuation")
    if p == 2:
        return (x & -x).bit_length() - 1
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def factors(n):
    # Complete trial division for the tiny input orders.
    p = 2
    while p * p <= n:
        if n % p == 0:
            r = v(n, p)
            yield p, r
            n //= p**r
        p += 1
    if n > 1:
        yield n, 1


def det(matrix):
    """Fraction-free elimination over Z, with row pivoting."""
    a = [row[:] for row in matrix]
    n = len(a)
    sign = prev = 1
    for i in range(n - 1):
        if a[i][i] == 0:
            j = next((j for j in range(i + 1, n) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                z = a[i][i]*a[j][k] - a[i][k]*a[j][i]
                a[j][k], rem = divmod(z, prev)
                require(rem == 0, "non-exact Bareiss division")
        prev = a[i][i]
    return sign*a[-1][-1] if n else 1


def smith(matrix, p):
    """Local exponents over Z/p^CAP. Reject saturation, including singularity."""
    n = len(matrix)
    require(all(len(row) == n for row in matrix), "matrix shape")
    mod = p**CAP
    a = [[x % mod for x in row] for row in matrix]
    result = []
    for i in range(n):
        best = CAP
        for j in range(i, n):
            for k in range(i, n):
                x = a[j][k]
                if x:
                    e = v(x, p)
                    if e < best:
                        best, u, w = e, j, k
                    if best == 0:
                        break
            if best == 0:
                break
        require(best < CAP, "unresolved exponent", p, i, n)
        result.append(best)
        a[i], a[u] = a[u], a[i]
        for row in a[i:]:
            row[i], row[w] = row[w], row[i]
        divisor = p**best
        inverse = pow(a[i][i] // divisor, -1, mod)
        pivot = [(x*inverse) % mod for x in a[i][i+1:]]
        # After the column below the pivot vanishes, clearing the pivot
        # row by column operations leaves this trailing square unchanged.
        for row in a[i+1:]:
            if row[i]:
                mult = row[i] // divisor
                row[i+1:] = [(x - mult*y) % mod for x, y in zip(row[i+1:], pivot)]
    require(result == sorted(result), "unordered exponents", result)
    return result


def sums(exponents):
    return list(accumulate(exponents, initial=0))


def minor(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def oracle(a, p):
    """All row and column subsets, independent of the Smith pivot rule."""
    for k, cost in enumerate(sums(smith(a, p))):
        sets = list(combinations(range(len(a)), k))
        minors = (det(minor(a, i, j)) for i in sets for j in sets)
        exact = min(v(x, p) for x in minors if x)
        require(cost == exact, "minor oracle", p, k, cost, exact)
        counts["exhaustive ranks"] += 1


# Polynomials in increasing degree order.
def mul(f, g, cap=None):
    size = len(f) + len(g) - 1
    if cap is not None:
        size = min(size, cap)
    h = [0]*size
    for i, x in enumerate(f[:size]):
        if x:
            for j, y in enumerate(g[:size-i]):
                h[i+j] += x*y
    return h


def power(f, n, cap=None):
    g = [1]
    for _ in range(n):
        g = mul(g, f, cap)
    return g


def divide(f, d):
    require(d[-1] == 1, "nonmonic polynomial")
    m = len(d)-1
    t = list(f) + [0]*max(0, m-len(f))
    q = [0]*(len(t)-m)
    for i in reversed(range(len(q))):
        q[i] = t[i+m]
        if q[i]:
            for j, c in enumerate(d[:-1]):
                t[i+j] -= c*q[i]
    return q, t[:m]


def crt(ds, weight=(1,)):
    """Monomial columns weight*X^j reduced separately in each target."""
    size = sum(len(d)-1 for d in ds)
    rows = []
    for d in ds:
        _, col = divide(weight, d)
        cols = []
        for _ in range(size):
            cols.append(col)
            nxt = [0] + col[:-1]
            col = [x-col[-1]*y for x, y in zip(nxt, d)] if col[-1] else nxt
        rows.extend(map(list, zip(*cols)))
    return rows


def global_matrix(order, n):
    phi = {}
    for d in range(1, order + 1):
        if order % d == 0:
            poly = [-1] + [0]*(d-1) + [1]
            for e, f in phi.items():
                if d % e == 0:
                    poly, rem = divide(poly, f)
                    require(not any(rem), "cyclotomic division", order, d, e)
            phi[d] = poly
    return crt([power(f, n) for f in phi.values()])


def shifted(p, r):
    # Geometric sums for prime power orders, evaluated at 1+t.
    fs = [[0, 1]]
    for i in range(r):
        a = p**i
        fs.append([sum(comb(a*j, k) for j in range(p))
                   for k in range((p-1)*a + 1)])
    return fs


def pivot(p, dpoly, g, degree, weight, upper_degree):
    """Check entry and tail estimates, all partial sums and largest exponent."""
    a = crt([dpoly], g)
    exps = smith(a, p)
    m = len(a)
    d = upper_degree
    # w = 1/degree for Eisenstein branches, w = 2 for the t branch.
    w_num = 2 if dpoly[0] == 0 else 1
    require(w_num*d > degree, "weight gap")
    for i, row in enumerate(a):
        for j, x in enumerate(row):
            tail = x - (g[i-j] if 0 <= i-j < len(g) else 0)
            base = d*weight - i + j
            require(not x or d*v(x, p) >= base, "entry bound", p, i, j)
            require(not tail or d*degree*v(tail, p) >=
                    degree*base + (w_num*d-degree)*(m-i), "tail bound", p, i, j)
    for k, cost in enumerate(sums(exps)):
        require(d*cost >= d*k*weight - k*(m-k), "pivot lower", p, m, k)
        counts["pivot ranks"] += 1
    require(exps[-1] <= weight + (m+d-2)//d, "largest pivot", p, m)
    counts["pivots"] += 1
    return exps


def assembled(fs, p, n, paired):
    """Descending local blocks. Stop with two targets in the dyadic case."""
    ds = [power(f, n) for f in fs]
    degs = [len(f)-1 for f in fs]
    r = len(fs)-1
    exps = [0]*(degs[r]*n)
    g = ds[r]
    stop = 2 if paired else 0
    for i in reversed(range(stop, r)):
        d, e = degs[i:i+2]
        require(all((n*l-1)*e <= (e-d)*d*n for l in degs[:i]), "split", p, i)
        exps.extend(pivot(p, ds[i], g, d, n*(r-i), e))
        g = mul(g, ds[i])
    if paired:
        exps.extend(smith(crt(ds[:2], g), p))
    return sorted(exps)


def global_checks():
    orders = list(range(2, 21)) + [24, 25, 27, 30, 32, 36, 45, 54]
    for order in orders:
        ps = list(factors(order))
        for n in range(1, 5 if order <= 20 else 4):
            a = global_matrix(order, n)
            expected = prod(p**(n*n*(order//p**r)*sum(p**j for j in range(r)))
                            for p, r in ps)
            require(len(a) == order*n and abs(det(a)) == expected, "det", order, n)
            counts["global matrices"] += 1
            for p, r in ps:
                direct = smith(a, p)
                copies = order//p**r
                local = assembled(shifted(p, r), p, n, p == 2 and r >= 2)
                require(direct == sorted(local*copies), "assembly", order, n, p)
                require(sum(x > 0 for x in direct) == n*order//p, "rank", order, n, p)
                if n == 1:
                    exact = [r-i for i, f in enumerate(shifted(p, r))
                             for _ in range((len(f)-1)*copies)]
                    require(direct == sorted(exact), "thin spectrum", order, p)
                counts["prime comparisons"] += 1
                if len(ps) > 1:
                    counts["mixed prime comparisons"] += 1
                if (order, n) in [(12, 3), (54, 2)]:
                    print(f"J({order},{n}) at {p}, exponent multiplicities {dict(Counter(direct))}")


def other_towers():
    for p in [2, 3, 5]:
        fs = [[0, 1]] + [[p*(p-1)] + [p*(-1)**j*(j+1) for j in range(1, d)] + [1]
                         for d in [3, 7, 18]]
        for n in range(1, 4):
            a = crt([power(f, n) for f in fs])
            require(smith(a, p) == assembled(fs, p, n, False), "other tower", p, n)
            counts["noncyclotomic matrices"] += 1


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def corners():
    for b in range(1, 17):
        for length in range(1, b+1):
            for p in [2, 3, 5]:
                a = crt([[0]*length + [1]], power([p, 1], b))
                for k, cost in enumerate(sums(smith(a, p))):
                    start = length-k
                    num = prod(fac(b+j)*fac(j) for j in range(k))
                    den = prod(fac(start+j)*fac(b-start+j) for j in range(k))
                    low = k*(b-start)
                    corner = abs(det(minor(a, range(start, length), range(k))))
                    require(den*corner == p**low*num, "corner product", p, b, length, k)
                    require(low <= cost <= v(corner, p), "corner bound", p, b, length, k)
                    counts["binomial ranks"] += 1
    for b in range(25):
        for h in range(25-b):
            m = [[choose(b+j, 2*j-i) for j in range(h)] for i in range(h)]
            num = prod(fac(2*(h+i))*fac(b+i)*fac(i) for i in range(b))
            den = prod(fac(2*i)*fac(b+h+i)*fac(h+i) for i in range(b))
            require(abs(det(m))*den == num, "central product", b, h)
            counts["central determinants"] += 1


def displacement(n, k):
    """Optimize exactly by scanning candidate columns in increasing order."""
    best = [0]
    for l in range(n):
        if len(best) <= k:
            best.append(None)
        for j in reversed(range(min(k, l+1))):
            score = min(l, n-k+j-l)
            candidate = best[j]+score
            if best[j+1] is None or best[j+1] < candidate:
                best[j+1] = candidate
    if n <= 12:
        brute = max(sum(min(l, n-k+j-l) for j, l in enumerate(cols))
                    for cols in combinations(range(n), k))
        require(brute == best[k], "optimization oracle", n, k)
        counts["enumerated maxima"] += 1
    a = max(0, (2*n-3*k)//4)
    cols = [a+j for j in range(k)]
    rows = [min(2*l, n-k+j) for j, l in enumerate(cols)]
    require(0 <= best[k] - (sum(rows)-sum(cols)) <= k, "rounding", n, k)
    block = [[choose(l, i-l) for l in cols] for i in rows]
    c = min(n-k-2*a, k)
    b, h = a+c, k-c
    central = [[choose(b+j, 2*j-i) for j in range(h)] for i in range(h)]
    require(det(block) == det(central) != 0, "central reduction", n, k)
    counts["optimized ranks"] += 1
    return best[k]


def substitution(g, n, r):
    # Compute B directly in t from G(1+t) and t(2+t).
    col = g[:n]
    cols = []
    for _ in range(n):
        cols.append(col)
        col = mul(col, [0, 2, 1], n)
    a = list(map(list, zip(*cols)))
    # Separately form normalized higher factors in z and invert by recursion.
    h = [1] + [0]*(n-1)
    for j in range(3, r+1):
        f = [1] + [comb(2**(j-2), i)*2**(i-1) for i in range(1, n)]
        h = mul(h, power(f, n, n), n)
    inv = [1]
    for j in range(1, n):
        inv.append(-sum(h[i]*inv[j-i] for i in range(1, j+1)))
        require(h[j] % 2**((j+1)//2) == inv[j] % 2**((j+1)//2) == 0,
                "higher factors", n, r, j)
    u = mul(h, power([1, 1], n), n)
    for i in range(n):
        for j in range(n):
            scaled = sum(choose(l, i-l)*2**l*u[l-j] for l in range(j, i+1))
            require(a[i][j] == 2**((r-1)*n+j-i)*scaled, "scaling", n, r, i, j)
    return a


def dyadic():
    for n in range(1, 25):
        maxima = [displacement(n, k) for k in range(n+1)]
        ds = [power(f, n) for f in shifted(2, 5)]
        g = [1]
        for r in range(2, 6):
            g = mul(g, ds[r])
            pair = smith(crt(ds[:2], g), 2)
            a = substitution(g, n, r)
            if (n, r) in [(6, 2), (5, 4)]:
                oracle(a, 2)
            b = smith(a, 2)
            doubled = sorted(b+b)
            diff = [x-y for x, y in zip(sums(pair), sums(doubled))]
            require(all(0 <= x <= k for k, x in enumerate(diff)) and diff[-1] == n,
                    "paired sums", n, r, diff)
            counts["paired ranks"] += len(diff)
            L = (r-1)*n
            slack = [cost - (L*k + comb(k, 2) - maxima[k]) for k, cost in enumerate(sums(b))]
            require(min(slack) >= 0 and slack[-1] == 0, "dyadic lower", n, r, slack)
            require(b[-1] <= L + 3*n, "largest substitution", n, r)
            counts["substitution ranks"] += len(slack)
            if n == 24:
                print(f"dyadic r={r}, n={n}, maximum lower-bound slack {max(slack)}, "
                      f"final pair difference {diff[-1]}")


def controls():
    require(smith([[2**(CAP-1)]], 2) == [CAP-1], "precision boundary")
    try:
        smith([[2**CAP]], 2)
    except ArithmeticError as exc:
        require(exc.args[0][0] == "unresolved exponent", "unexpected failure", exc)
    else:
        raise ArithmeticError("saturation accepted")
    print("precision control accepted 191 and rejected saturation at 192")
    for order, n, p in [(2, 3, 2), (3, 2, 3), (4, 2, 2), (6, 1, 2), (6, 1, 3), (6, 1, 5)]:
        oracle(global_matrix(order, n), p)
    known = smith(global_matrix(4, 1), 2)
    require(known == [0, 0, 1, 2] and known != [0, 0, 0, 3], "control", known)
    print("positive control J(4,1) at 2", known, "rejected [0, 0, 0, 3]")
    for n in range(3, 9):
        d0, d1, g = [power(f, n) for f in shifted(2, 2)]
        wrong = sorted([0]*(2*n) + smith(crt([d1], g), 2) + smith(crt([d0], mul(g, d1)), 2))
        true = smith(global_matrix(4, n), 2)
        if wrong != true:
            require(sum(wrong) == sum(true), "false split determinant")
            require(true == assembled(shifted(2, 2), 2, n, True), "true paired control")
            print(f"negative control J(4,{n}) at 2, rejected separate pivots")
            print("  actual positive exponents", [x for x in true if x])
            print("  false positive exponents ", [x for x in wrong if x])
            return
    raise ArithmeticError("negative control did not discriminate")


if __name__ == "__main__":
    print("Python", platform.python_version(), "precision cap", CAP)
    for path in [Path(__file__).resolve().parents[1] / "preprints" / "smith-spectra-of-ramified-jets-and-the-cyclotomic-chinese-remainder-theorem-2026-12-30" / "build" / "main.tex", Path(__file__)]:
        print("SHA256", path.name, sha256(path.read_bytes()).hexdigest())
    controls()
    global_checks()
    other_towers()
    corners()
    dyadic()
    for label in sorted(counts):
        print(f"{label} = {counts[label]}")
    print("PASS for the stated finite tests only")
