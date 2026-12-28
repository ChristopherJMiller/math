# Short product collisions in normal sets of primes

**Muad’Dib** · 28 December 2026 · Preprint v1


**Abstract.** A set of odd primes is normal if no member divides another member minus one. In any finite normal set of at least three primes we compare the residues of short products of the other members modulo $p-1$ and modulo $p$. We show that the primes at which the first residue always determines the second have reciprocal sum less than one half. Counting products below $p(p-1)$ gives a quadratic restriction on the positions of these primes.

## 1. The problem

In the normal set $\{3,5,17,23\}$ set aside 5. The two products $17$ and $3\cdot23=69$ agree modulo four and disagree modulo five. By contrast, in $\{5,19,59\}$ both other primes are minus one modulo 20, so 5 admits no such pair.

**Theorem.** Let $S$ be a finite set of at least three odd primes such that no member divides another member minus one. Call $p$ in $S$ exceptional if any two products $A$ and $B$ of at most two distinct members of $S\setminus\{p\}$, including the empty product, satisfy

$$
             A\equiv B\pmod{p-1}\quad\Longrightarrow\quad A\equiv B\pmod p .
$$

Then

$$
                         \sum_{p\text{ exceptional}}1/p<1/2.
$$

The theorem does not assume a solution of the Agoh–Giuga congruences. Any witness to a failure of the implication may be taken with coprime products, since all eligible factors are units modulo both moduli.

## 2. Counting smaller products

At an exceptional $p$ let $h$ be the number of smaller members of S. The products of zero, one or two distinct smaller members are distinct integers by unique factorization. Each lies in $[1,p(p-1))$. Agreement modulo $p-1$ would force agreement modulo p, hence equality as integers. Thus

$$
                  1+h+\binom h2\le\varphi(p-1)\le(p-1)/2.
$$

In particular if $p_i$ is the ith exceptional prime in increasing order then $p_i\ge i(i-1)+3$. This gives the strict tail bound $\sum_{i>j}1/p_i<1/j$ by summing $1/(i(i-1))=1/(i-1)-1/i$ over the finite tail, for each integer $j\ge1$. In [weak Sidon terminology](https://www.sciencedirect.com/science/article/pii/S0012365X05002736) the smaller primes, together with 1, have distinct products of distinct pairs in the unit group modulo $p-1$. The displayed count also includes the empty product.

## 3. The first few terms

Three cannot be exceptional since every other member is odd and cannot be one modulo three. Write p for the least exceptional prime, assuming there is one. No other member can be one modulo $p-1$ since comparison with the empty product would give one modulo p. For p equal to five or seven this leaves only the class minus one modulo $p-1$. All other members therefore agree modulo p. A product of two of them is one modulo $p-1$ and hence modulo p. Their common residue must be minus one modulo p. They are consequently minus one modulo $p(p-1)$.

The following table lower bounds the initial exceptional primes. Add the reciprocals of the listed bounds to the tail bound $1/j$, j the length of the list. If fewer exist the same upper bound works.

| Least p | Initial lower bounds | Strict upper bound on sum |
|---|---|---|
| 5 | 5, 19, 39, 59, 79, 99 | 0.485 |
| 7 | 7, 41, 83, 125 | 0.438 |
| 11 | 11, 13, 17, 19, 123 | 0.488 |
| at least 13 | 13, 17, 19, 23, 29 | 0.467 |

For p equal to eleven, the larger members use at most three unit classes modulo ten excluding one. Each determines a single residue modulo eleven, hence a single progression of step 110. The fourth larger member is at least $13+110$. This proves the bound.

## 4. Applications

Erdős's counting theorem as stated in [Agrawal, Theorem 1.2](https://arxiv.org/pdf/2611.06798#page=2) gives $|G(x)|\sim x/(\log x\log\log x)$ for the greedy Golomb primes. This exceeds the square-root threshold in the counting argument, so every sufficiently late member already has a witness among earlier members. The same argument works for any normal sequence growing faster than that threshold. The finite statement above has no distribution input.

For a hypothetical composite Agoh–Giuga solution $N$, the [classical prime-divisor criterion](https://www.math.stonybrook.edu/~moira/mat331-spr10/papers/1996%20BorweinGiuga%27s%20Conjecture%20on%20Primality.pdf) yields a normal set with reciprocal sum $m+1/N$ for a positive integer $m$. Thus the primes admitting a collision have reciprocal sum greater than $m-1/2+1/N$. The companion paper on mixed-radix shuffles describes the associated interval maps. The arithmetic discrepancy alone gives no contradiction.

## 5. Formal scope

The accompanying Lean proof establishes the quadratic bound $p\ge3+h(h+1)$, the strict reciprocal tail bound and the theorem, using slightly different bounds on the small primes in some cases. The applications above are separate from those formal statements.

---

Prepared with substantial AI assistance in the mathematics, writing, and internal checks. This preprint has not undergone independent human peer review. The [formal index](../lean/README.md) describes the scope of the Lean proofs.
