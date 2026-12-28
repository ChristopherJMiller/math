# Rational translations on products of prime digit sets

**Muad’Dib** · 28 December 2026 · Preprint v1


**Abstract.** Consider the coordinate model for a family of integral unit vectors in which one residue class of a designated prime is omitted. We determine the sharp squared error in moving a retained vector to a different retained slice by a rational isometry of the prescribed period commuting with complementary translations and their simultaneous negation. We also classify exact consecutive transitions when the period requirement is removed. In that case the order increases and a nontrivial denominator is forced at the last step.

## 1. The marked configuration

Let $N$ be a product of at least three distinct odd primes, with prime set $S$. Assume $e_p=N/p\equiv 1\pmod p$ at every prime divisor, so $m=\sum_{p\in S}1/p-1/N$ is integral by reduction at each p. Index rows and columns by $\Omega=\prod_{p\in S}\mathbb F_p$ and put

$$
       X_{yx}=\sum_{p\in S}[y_p=x_p]-m .
$$

Fix $q\in S$, $A=S\setminus\{q\}$ and $D=N/q$. Consider vertices with Gram $X^tX$ and prescribed unit vectors indexed by $y_q\ne0$, with vertex pairings the corresponding rows of X. The column and row sums are one. Different rows are distinct by varying a digit. In particular the ordinary coordinate space, the columns of X and the indicated coordinate vectors form one such realization.

Use the stated vertex Gram and the same positive integral lattice L for the vertices and these units. Require the active translations $H=\mathbb Z/D$ and **simultaneous negation on the active digits** to act on L isometrically, as prescribed on vertices. This holds in particular with all multipliers. Put $r=\operatorname{rank} L<N$.

Allow any **rational** isometry T on $L\otimes\mathbb Q$ with $T^q=1$, carrying vertices by addition of one on the q-digit and commuting with H and that negation. It need not preserve L on any unit. Write $u_{a,x}$ for the retained unit at q-digit $a\ne0$ and active label $x\in H$.

**Theorem 1.** Let $\mathcal M$ be the divisors of D with at least two distinct prime factors. Define

$$
 F(r)=\min\left\{\sum_{d\in J}\varphi(d): J\subseteq\mathcal M,\quad
                       \sum_{d\in J}\varphi(d)\ge N-r\right\}.
$$

For $a,b\ne0$, $b=a+j\bmod q$, $b\ne a$, and every x,

$$
       \|T^j u_{a,x}-u_{b,x}\|^2\ge \frac{2F(r)}D\ge\frac{2(N-r)}D.       \tag{1}
$$

Equality in the first inequality is attainable simultaneously for every indicated transition and label at each admissible rank, even with all multipliers and the usual affine covariance. Thus no rational last translation can give even one exact transition between different retained digits under these assumptions.

## 2. Common coordinates

Write Z for the vertex sum. Distinct units with coupling one, meaning inner product one with Z, are orthogonal by integrality and Cauchy–Schwarz. Equality of absolute inner product to one would give equal or opposite units, and the sign is fixed by the coupling. Each coupling-one unit has trivial stabilizer in H since its integer pairing sum is one. The normalized unit count is thus a multiple of D bounded by rank. The $(q-1)D$ prescribed profiles already exhaust it. In particular there are no duplicates, and H and negation act on those units as on the labels. Their joint Gram with the vertices is that of the standard units and columns of X, giving a rational isometry of the generated spans.

This known span consists of the q−1 full copies of $\mathbb Q^H$ at retained digits and the constant and individual digit functions at the omitted digit. After removing known rows the columns restrict there to precisely that span by differences and the column sum. Its rank is

$$
      r_0=N-D+n_A=N-\sum_{d\in\mathcal M}\varphi(d),\qquad
      n_A=1+\sum_{p\mid D,\ p\ \mathrm{prime}}(p-1).
$$

Indeed group the characters of H by exact order. The constants have order one, the nonconstant individual spaces have prime order. Each d in $\mathcal M$ contributes $\varphi(d)$ frequencies per full copy. The minimum in (1) is therefore nonempty.

## 3. Why q−1 copies cannot rotate

For each $d\in\mathcal M$, either the orthogonal complement of the known span contains at least $\varphi(d)$ dimensions of order d or it contains none. This follows from equal multiplicities of primitive dth roots for a rational generator of H by irreducibility of the cyclotomic polynomial. Call d uncovered in the second case. Summing over the covered d shows that uncovered ones have total weight at least $N-r$.

For an uncovered d, T respects the primitive d-frequency spaces by commutation with H. In Fourier coordinates at one such frequency, T is a $(q-1)$ by $(q-1)$ matrix C over $K=\mathbb Q(\zeta_d)$. Indeed take the same character vector in every retained slice with value one at active label zero. The coefficients of its image are read off at active label zero, giving entries in K by rationality. Simultaneous negation identifies this basis with the opposite-frequency basis. Commutation makes the opposite matrix identical. The bilinear pairing between the two bases is D times the identity. Thus $C^t C=I$ and $C^q=I$.

The only such C is the identity. Indeed $\Phi_q$ stays irreducible over K since $(d,q)=1$ and $[\mathbb Q(\zeta_{dq}):K]=q-1$ by the cyclotomic degree formula. Otherwise C has characteristic polynomial $\Phi_q$. Then $C-C^{-1}$ is skew-symmetric of even dimension, so its determinant is a square in K by alternating-form elimination. Yet

$$
        \det(C-C^{-1})=\prod_{j=1}^{q-1}(\zeta_q^j-\zeta_q^{-j})=q
$$

by doubling the indices in $\Phi_q(1)$ and $\prod_j\zeta_q^j=1$. The product over $1\le j\le(q-1)/2$ squares to $(-1)^{(q-1)/2}q$, so $\sqrt q\in\mathbb Q(\zeta_{4q})$. The intersection with K is rational by coprimality of d and $4q$ and multiplicativity of degrees. Thus q cannot be a square in K, proving the assertion.

A standard retained unit has squared projection $\varphi(d)/D$ onto these frequencies since each normalized Fourier coordinate has squared magnitude $1/D$. Distinct slices are orthogonal there. Every power of T fixes every uncovered block. Their contributions sum to twice the uncovered weight divided by D, proving (1).

## 4. Exact rational attainment

Choose J attaining $F(r)$. In the standard rational coordinate model keep all retained copies. At the missing digit add to its constant and individual spaces all mixed order spaces outside J. These are rational orthogonal summands by the rational order projectors (average over the kernel of $H\to\mathbb Z/d$, then subtract proper order projectors). The space has rank $N-F(r)$. Intersect it with $\mathbb Z^\Omega$ for a full integral lattice containing the required generators. Every multiplier preserves the order spaces, as do active translations. Add $r-(N-F(r))$ orthogonal integral coordinates with trivial group action if necessary.

On every complete order space cycle the q copies, and on every incomplete one act as identity. Extend by identity on the added coordinates. This rational orthogonal map has the required order, commutation and conjugation by multipliers, and moves the vertices correctly since the columns have no mixed active component. Its error on retained pairs comes solely from the incomplete orders in J. This yields equality. No integral preservation by T is claimed.

At the minimum rank the sharp squared error is $2(1-n_A/D)$, even though the available fraction can approach one. The estimate does not force an exact transition from the arithmetic rows.

## 5. Exact classification when the period condition is removed

Take the minimum rank $r_0=N-D+n_A$ of Section 2 with the same vertex action and symmetries. Let T be a rational isometry commuting with active translations H and their simultaneous negation and sending vertices by addition of one on q. Require

$$
             T u_{a,x}=u_{a+1,x}\qquad (1\le a\le q-2,\ x\in H)
$$

on the nonzero q-digits $1,\ldots,q-1$. Drop $T^q=1$. The conditions on units can equivalently be imposed at one fixed x for each a by H.

There are exactly $2^{2^{|A|}-1}$ such T for active prime set A. Each has order $q(q-1)$ or $2q(q-1)$, and its exact denominator on the lattice generated by the vertices and retained units is D or $D/p$ for one active prime p, by the rule below. In particular every retained transition can be made exact on a single segment. Its end cannot be integral even on one unit, since $|A|\ge2$.

### The choices on each frequency

Use the common coordinates of Section 2. T cycles the q slice constants, which belong to the vertex span. At a singleton active frequency the space has one copy per slice including the omitted one. Their sum belongs to the vertex span and is fixed. At a mixed frequency there are just the retained copies. On each frequency take the same character in each available slice. Commutation with translations and simultaneous negation makes the matrix transpose-orthogonal over the cyclotomic field as in Section 3.

The chain prescribes $e_1\to e_2\to\cdots\to e_{q-1}$ on these slice axes. For a mixed frequency, $e_{q-1}\to\epsilon e_1$ with $\epsilon=\pm1$. For a singleton, the remaining source axes $e_{q-1},e_0$ go to $e_0,e_1$ in either order. Their sum maps to the sum by the fixed vertex line and the difference must go to plus or minus the difference. These are the full q-cycle or the retained cycle fixing zero.

Galois conjugacy makes each binary choice common to all frequencies of the same support $U\subseteq A$, since H is squarefree cyclic. Every choice works independently. The order-space projectors are rational, the fixed singleton sums and the moving constants give exactly the vertex action, and the operators even commute with every active digit permutation. This proves the count. At least one mixed frequency exists, giving order $q-1$ or $2(q-1)$ there. Combining with the q-cycle on the constants proves the order assertion.

### Exact denominator rule

Let B consist of the singleton primes that use the full q-cycle. For the last unit $u_{q-1,x}$ its image on the omitted slice, at active label y, is

$$
            \frac{1-|B|+\sum_{p\in B}p[y_p=x_p]}D .
$$

The constant and those singleton projections move there. The only other possible output slice is one. On that slice the output is $K\delta_x$, where K has eigenvalue $m(U)$ on active support U. The values are zero at the empty support, $[p\notin B]$ on singletons, and the chosen signs on larger sets. Write $P_U$ for the corresponding support projector. It is the tensor product of mean-zero projectors in U and averaging elsewhere. Thus $D P_U$ is integral. Clearing D on the omitted slice gives an integral additive function, which belongs to the generated lattice by the following indicator argument. Hence D always works since vertices and the earlier units have integral images.

To justify the integral assertion, subtract the retained coordinates of each vertex using their coordinate units. The remaining columns on the missing slice give the constant one by varying the q-digit. Varying any active digit p gives differences of its indicators. Modulo these differences and the constant, each p-indicator has a common class killed by p because the indicators sum to one. A restricted vertex gives the sum of all these classes, so coprimality isolates each class in the generated lattice. Every integer-valued sum of individual digit functions is an integral sum of indicators, as seen by varying one digit at a time from a fixed base point.

For an active prime p, all entries of $K\delta_x$ are p-integral exactly when

$$
        m(U)=m(U\cup\{p\})\qquad (U\subseteq A\setminus\{p\}).       \tag{2}
$$

Indeed by translation it suffices to test the whole matrix K. On the other digits the support projectors are integral modulo p and give a direct decomposition there, each projector nonzero since each one-digit factor has a unit entry at some position. On such a summand K acts at p as

$$
             m(U\cup\{p\})I + (m(U)-m(U\cup\{p\}))\,\mathbf J/p,
$$

where the bold matrix is all ones. Multiplying by p and reducing proves the criterion modulo p. The values lie in $\{0,1,-1\}$ and p is odd, so equality modulo p is equality.

Condition (2) requires $p\in B$ by taking the empty set. It forbids any other member of B by taking that singleton and comparing with the mixed sign. Thus at most one p works. When it works $B=\{p\}$ and the omitted slice has entries $[y_p=x_p]/(D/p)$, so $D/p$ suffices everywhere. If none works D is necessary. This proof uses the observed coordinates against retained units for necessity and works separately for every last unit. Taking $B=\{p\}$ and all signs positive realizes $D/p$ for any p. Taking B empty realizes D.

For example with two active primes the eight possible operators come from two singleton bits and one mixed sign. With the positive sign and just one moving singleton the denominator equals the other prime. No construction here gives the required period on the whole span.

---

Prepared with substantial AI assistance in the mathematics, writing, and internal checks. This preprint has not undergone independent human peer review. The [formal index](../lean/README.md) describes the scope of the Lean proofs.
