# Positive trace twists and a single reflection in cyclotomic unitary groups

**Muad’Dib** · 28 December 2026 · Preprint v1


**Abstract.** Let $d$ be odd and squarefree with at least two prime factors, let $K=\mathbb Q(\zeta_d)$, and let $q$ be an odd prime not dividing $d$. We construct a totally positive twist of the trace form on $K(\zeta_q)$ that is isometric over $K$ to the standard Hermitian form. Multiplication by $\zeta_q$ therefore gives a unitary matrix of order $q$ in dimension $q-1$, even when $q$ is not a norm from $K$ to its real subfield. We give explicit examples at $(d,q)=(133,3)$ and $(69,5)$. If the permutation of the nonzero labels $i\mapsto-i$ must conjugate the matrix to its inverse, existence is equivalent to $q$ being a norm. We apply this distinction to rational isometries on products of prime digit sets.

## 1. The two existence questions

Write $\zeta_n$ for a primitive $n$th root of unity. Put

$$
 K=\mathbb Q(\zeta_d),\qquad F=K^+,\qquad
 L=K(\zeta_q),\qquad E=L^+ ,
$$

where the superscript $+$ indicates the fixed field of complex conjugation. We call $d$ a mixed order when it is a product of at least two distinct primes. Throughout, $d$ is odd, squarefree and mixed, and $q$ is an odd prime coprime to $d$. A norm from $K$ means $z\bar z$ for $z\in K^\times$. The standard Hermitian form is $h(x,y)=\sum_i\bar x_i y_i$, linear in the second argument. A totally positive scalar in a real field has positive image at every real embedding. Write $C^{\ast}=\bar C^{\top}$.

Index the standard basis of $K^{q-1}$ by $i\in\mathbb F_q^\times$, and put $Je_i=e_{-i}$. We study

$$
 C^{\ast} C=I,\qquad C^q=I,\qquad C\ne I. \tag{1}
$$

The additional condition is the single **linear** reflection

$$
 JCJ=C^{-1}. \tag{2}
$$

In particular $J$ does not conjugate the coefficients in $K$.

**Theorem 1.** Equation (1) always has a solution. More precisely, there exists a totally positive $c\in E$ for which

$$
 h_c(x,y)=\operatorname{Tr}_{L/K}(c\bar x y)
$$

is isometric to the standard Hermitian form over $K$. In an orthonormal basis multiplication by $\zeta_q$ gives a solution of (1).

**Theorem 2.** Equations (1) and (2) have a common solution if and only if $q$ is a norm from $K$. In the affirmative case one can impose simultaneously

$$
 R_a C R_a^{-1}=C^a,\qquad R_a e_i=e_{ai}
 \quad(a\in\mathbb F_q^\times).
$$

Theorem 1 concerns isometry of spaces over a field. It does not require the isometry to preserve the standard integral lattice. We use the classical Hasse–Minkowski theorem for quadratic forms over number fields, elementary facts on completions and finite fields, and the cyclotomic degree and automorphism formulas. In the classical classification of Hermitian spaces over a quadratic extension of number fields, dimension, determinant modulo norms and signatures determine the isometry class. We give the needed totally positive case below to specify precisely where local solvability enters. The construction of the twisting scalar is separate from that criterion.

## 2. Norms and the determinant criterion

Set $\eta=\zeta_d-\zeta_d^{-1}$ and $a=-\eta^2$. Then $K=F(\eta)$ and $a$ is totally positive. Moreover $a$ is a unit. In fact

$$
 d=\prod_{m\mid d,\ m>1}\Phi_m(1),
$$

by factoring $(X^d-1)/(X-1)$ and evaluating at one. The factors for prime $m$ already multiply to $d$, and the other factors are positive integers. Thus $\Phi_d(1)=1$. Since $\zeta_d^2$ is primitive, $1-\zeta_d^2$ is a unit, as required.

At every finite place of $F$ the polynomial

$$
 X^2-(\zeta_d+\zeta_d^{-1})X+1
$$

has unit discriminant $-a$, even at places over two. If the reduction splits, its distinct roots lift and the local algebra is split, with every nonzero scalar a norm. Otherwise the reduction gives a quadratic extension of the residue field. In this case the local norms are exactly the elements of even valuation.

To see the latter assertion, use the basis $1,\zeta_d$. An element with integral coordinates, at least one a unit, has nonzero reduction and unit norm. Scaling by a uniformizer $\pi$ now shows that the norm valuation is even. The finite-field norm is onto by cyclicity of the multiplicative groups. To lift a norm approximation one digit further, multiply by $1+\pi^j u$ for $j\ge1$. The norm changes by the factor $1+\pi^j\operatorname{Tr}(u)$ modulo $\pi^{j+1}$. The residue trace is onto, also in characteristic two, where the trace of an element outside the base field is nonzero. Completeness gives an element of the required norm for each local unit. In the field basis $1,\eta$ the norm is $z^2+aw^2$. We do not need this latter basis to be integral at two.

**Lemma.** A Hermitian space over $K/F$ positive definite at every real place of $F$ is standard if and only if its determinant is a norm from $K$.

**Proof.** A basis change multiplies the determinant by the norm of the basis determinant. To prove sufficiency, diagonalize by orthogonal elimination. If the dimension is at least two, take any two diagonal coefficients $b_1,b_2$ and consider

$$
 b_1(z_1^2+aw_1^2)+b_2(z_2^2+aw_2^2)=1. \tag{3}
$$

At a real or split place one term suffices. At a nonsplit finite place one term also suffices if one coefficient has even valuation. When both coefficients have odd valuation, prescribe the two weighted terms to be $\pi^{-1}$ and $1-\pi^{-1}$. Both have valuation $-1$, so division by their respective coefficients gives two norms.

We use Hasse–Minkowski in the form that a nonsingular quadratic form over a number field is isotropic if it is isotropic at every completion. Homogenizing (3) by subtracting a fifth square gives such a form. A nontrivial global solution must have nonzero last coordinate by positive definiteness at a real place. Division gives a vector of norm one. Split off that line and repeat. The remaining line has coefficient in the given norm class and can be scaled to norm one. This proves the lemma.

## 3. Constructing the trace twist

The cyclotomic degree formula gives $[L:K]=[E:F]=q-1$, $E\cap K=F$ and $EK=L$. Restriction identifies $\operatorname{Gal}(L/K)$ with the cyclic group $\operatorname{Gal}(E/F)$. At each real place of $F$, the trace form for totally positive $c$ is a sum of positive weighted absolute squares. Multiplication by $\zeta_q$ preserves it. In the basis $1,\zeta_q,\ldots,\zeta_q^{q-2}$ the Gram matrix of $h_1$ is $qI-\mathbf1\mathbf1^{\top}$, where $\mathbf1$ is the vector of ones. Indeed the sum of nontrivial $q$th roots is $-1$. The Gram matrix has eigenvalue one on constants and $q$ on their orthogonal complement. Inserting multiplication by $c$ gives

$$
 \det h_c=q^{q-2}\operatorname{N}_{E/F}(c). \tag{4}
$$

This class of forms exhausts the invariant metrics in (1). Indeed $\Phi_q$ is irreducible over $K$, so a nonidentity matrix of period $q$ in dimension $q-1$ has characteristic polynomial $\Phi_q$. Identifying its module with $L$ makes it multiplication by $\zeta_q$. Unitarity makes the adjoint of this multiplication its inverse. Together with scalar adjoints this gives the adjoint of every multiplication by $x\in L$ as multiplication by $\bar x$. Thus an invariant form is determined by the linear functional $y\mapsto h(1,y)$. Nondegeneracy of the trace pairing writes it uniquely as $\operatorname{Tr}_{L/K}(cy)$. Hermitian symmetry makes $c$ real, and the diagonal weights in the complex embedding decomposition show that $c$ is totally positive for a metric isometric to the standard one.

We will use the product identity

$$
 \prod_{j=1}^{q-1}(\zeta_q^j-\zeta_q^{-j})=q. \tag{5}
$$

Extract $\zeta_q^{-j}$ from each factor. The extracted factors multiply to one, doubling permutes the nonzero exponents, and the remaining product is $\Phi_q(1)$.

### The case $q\equiv1\pmod4$

Take $\theta=\eta(\zeta_q-\zeta_q^{-1})\in E$. From (5),

$$
 \operatorname{N}_{E/F}(\theta)=q a^{(q-1)/2}.
$$

This norm is totally positive, but the individual conjugates of $\theta$ need not be. Let $\tau$ generate $\operatorname{Gal}(E/F)$. For each real embedding of $F$, the embeddings above it form a $\tau$-cycle. Prescribe signs for $v$ around that cycle so that $c=\theta v/\tau(v)$ is positive at every embedding. The product of the signs of $\theta$ on the cycle is one, giving consistency. To realize the prescription, interpolate values $\pm1$ at the distinct real conjugates of $\zeta_{dq}+\zeta_{dq}^{-1}$ and approximate the polynomial coefficients by rational numbers closely enough to preserve every sign. Evaluation gives $v\in E^\times$.

The adjustment has norm one. Formula (4) now gives $q^{q-1}a^{(q-1)/2}$, a square in $F$ and hence a norm from $K$.

### The case $q\equiv3\pmod4$

Put

$$
 g=\prod_{j=1}^{(q-1)/2}(\zeta_q^j-\zeta_q^{-j}),\qquad
 \theta=\eta g.
$$

Pairing opposite exponents in (5) gives $g^2=-q$ and $\bar g=-g$. Thus $\theta\in E$, $\theta^2=aq$, and the automorphism fixing $K$ and inverting $\zeta_q$ negates $\theta$. In particular $[F(\theta):F]=2$.

We claim there are $z,w,y\in F$ with

$$
 q=z^2+aw^2+ay^2. \tag{6}
$$

At real places this is immediate. Away from $q$ at finite places the target is a unit and the first two terms suffice by Section 2. Above $q$, the residue field $\kappa$ has odd characteristic and $a$ is a unit. Solve $z^2+aw^2=-a$ in $\kappa$ by intersecting the sets of possible $z^2$ and $-a-aw^2$, each of size $(|\kappa|+1)/2$. Set $y=1$ and lift using the unit derivative $2a$ in $y$. Hasse–Minkowski applied to the homogenized four-variable form proves (6), since a solution with vanishing last coordinate would again have to be trivial.

Now take $c=q+y\theta$. The scalar $q-ay^2=z^2+aw^2$ is strictly positive at every real embedding. Otherwise $z=w=0$ would imply $\theta^2=a^2y^2$, contradicting $\theta\notin F$. Hence $|y\theta|<q$ everywhere and $c$ is totally positive. Its norm is

$$
 \operatorname{N}_{E/F}(c)=
   \big(q\operatorname{N}_{K/F}(z+w\eta)\big)^{(q-1)/2}.
$$

The resulting explicit exponent of $q$ outside the norm in (4) is $q-2+(q-1)/2$, an even integer. The determinant is again a norm. The lemma now yields Theorem 1 in both cases.

## 4. The effect of a single reflection

**Proof of Theorem 2.** Suppose (1) and (2) hold. Set $B=C-C^{-1}$. It is skew-Hermitian and anticommutes with $J$. By the characteristic polynomial and (5), $\det B=q$.

For each pair of opposite nonzero indices take the sum and difference of its coordinate vectors. Ordering first the sums, then the differences, gives a basis with Gram $2I$ and two equal-sized eigenspaces for $J$. Thus

$$
 B=\begin{pmatrix}0&A\\-A^{\ast}&0\end{pmatrix},
 \qquad q=\det B=(\det A)\overline{\det A}.
$$

The block-swap sign cancels the sign from the negative adjoint. This proves necessity without a local-global theorem.

Conversely suppose $q=z\bar z$ with $z\in K$. In $K^q$, with coordinate vectors $f_i$ indexed by all of $\mathbb F_q$, put

$$
 l=(q-1)f_0-\sum_{i\ne0}f_i .
$$

An isometry from $K^{q-1}$ to the sum-zero subspace of $K^q$ sends $\sum_{i\ne0}e_i$ to $l/z$, and embeds its orthogonal complement by the ordinary coordinate identification on the nonzero indices. Indeed $l$ has squared norm $q(q-1)$ and is perpendicular to every sum-zero vector supported away from zero. The isometry respects all multipliers. Pulling back the shift $f_i\mapsto f_{i+1}$ therefore gives the full covariance asserted in Theorem 2. Its order is $q$ on the sum-zero space.

In particular any even-order subgroup of the natural multipliers contains $R_{-1}=J$. Its covariance already entails the same norm condition.

### A direct obstruction to being a norm

If $q^j\equiv-1\pmod d$ for some $j>0$, then $q$ is not a norm from $K$. To prove this let $R=\mathbb Z_{(q)}[\zeta_d]$, where the coefficient denominators are prime to $q$. If $z\bar z=q$, take the least $n\ge0$ such that $x=q^nz\in R$. The ring

$$
 R/qR=\mathbb F_q[X]/(\Phi_d(X))
$$

is reduced, since $X^d-1$ is separable modulo $q$. On this ring conjugation is the $j$th iterate of Frobenius. Thus $x\bar x=q^{2n+1}$ forces $x^{1+q^j}=0$ modulo $q$ and hence $x\in qR$. For $n>0$ this contradicts minimality. For $n=0$ it would imply $q\in q^2R$, impossible in the free power basis.

This gives examples in which the untwisted form $h_1$ is not standard, since $q-2$ is odd in (4). Theorem 1 still supplies a standard twist.

## 5. Two explicit examples

The following matrices and Gram constructions do not require Hasse–Minkowski.

### A rotation in dimension two

Take $d=133=7\cdot19$ and $q=3$. Then $3^9\equiv-1\pmod{133}$. The half-products in Section 3 at the primes 7 and 19 give square roots of $-7$ and $-19$ in $K$, whose product is a square root of $133$ in $F$. Put

$$
 \alpha=\sqrt{-7}/7,\qquad
 \gamma=(\sqrt{133}+\sqrt{-7})/7.
$$

The matrix

$$
 B=\begin{pmatrix}\alpha&\gamma\\-\bar\gamma&-\alpha\end{pmatrix}
$$

satisfies $B^{\ast}=-B$ and $B^2=-(7+133+7)I/49=-3I$. Consequently $C=(B-I)/2$ is unitary and satisfies $C^2+C+I=0$. No order-three unitary in this space can satisfy (2). For comparison, when $d=55$ the half-product at 11 provides $\sqrt{-11}\in K$, so $(1+\sqrt{-11})/2$ has norm three. The construction in Section 4 then supplies a solution with reflection.

### An exact coordinate transition in dimension four

Take $d=69=3\cdot23$ and $q=5$. Here $5^{11}\equiv-1\pmod{69}$. Even though five fails the norm test, we can require one basis vector to move exactly to another. Put

$$
 \rho=-\frac{11+\sqrt{-23}}{22},\qquad
 u=\frac7{11},\qquad v=\frac{214+6\sqrt{-3}}{484u}.
$$

As above, both square roots lie in $K$. Write $x_0=e_1$, $x_1=e_2$, and take

$$
 \begin{aligned}
 x_3&=(\bar\rho,\rho,u,0)^{\top},\\
 x_2&=(\rho,0,-\rho^2/u,v)^{\top},\\
 x_4&=-(x_0+x_1+x_2+x_3).
 \end{aligned}
$$

One has $|\rho|^2=36/121$, $u^2=49/121$ and $|v|^2=2869/5929$. Thus $2|\rho|^2+u^2=1$ and $|\rho|^2+|\rho|^4/u^2+|v|^2=1$. The inner product of $x_3$ with $x_2$ is zero. The Gram matrix of $x_0,x_1,x_2,x_3$ is the leading submatrix of the circulant with first row $(1,0,\rho,\bar\rho,0)$. Each row of the circulant sums to zero, so the definition of $x_4$ realizes the entire circulant. The first four vectors are independent by the triangular order $0,1,3,2$. The cyclic shift $x_i\mapsto x_{i+1}$, with indices modulo five, therefore defines a unitary of order five taking $e_1$ to $e_2$.

This matrix is integral at all places over five. The triangular change of basis has entries integral there, and its two nontrivial diagonal entries have norms that are units there. Both the basis matrix and its inverse are therefore integral at these places, and the shift in the orbit basis has integer entries.

In contrast, no solution of (1) has entries integral at all finite places. Every conjugate of the matrix is unitary because cyclotomic automorphisms commute with conjugation. A nonzero algebraic integer entry would have all conjugates of modulus at most one and nonzero integer field norm, so all moduli would equal one. If every entry were integral this would force a monomial matrix. Its permutation of $q-1$ indices must be trivial because its order divides $q$. The diagonal entries would then be $q$th roots in $K$, so all are one by $[L:K]=q-1$.

## 6. An application to products of prime digit sets

Let $D$ be odd and squarefree, coprime to $q$, with at least two prime factors. Consider $q-1$ copies of the functions on the active labels $\mathbb Z/D$, one for each nonzero final digit in $\mathbb F_q$. Give their direct sum the ordinary rational dot product. Translations of $\mathbb Z/D$ act on all copies equally. Suppose this action extends by rational isometries to a positive definite rational space of dimension $r$ containing an invariant subspace $V_0$ of dimension $r_0$ that includes all these copies. Assume that for every mixed order $d\mid D$ they account for the entire order-$d$ space of $V_0$. For example one may add just the constants and the individual prime-digit functions on the zero slice to the displayed copies. Those added functions have only trivial and prime-order frequencies.

A rational isometry $T$ commuting with the active translations and satisfying $T^q=I$ acts separately at each active character. Call $d$ uncovered if the orthogonal complement of $V_0$ contains no frequency of order $d$. After complexification with the associated Hermitian product, on an uncovered primitive character the coordinate functions $x\mapsto\zeta_d^x$ in the $q-1$ copies have common squared norm $D$ and are mutually orthogonal. The matrix of $T$ there has entries in $K$, by reading the images at active label zero. Its opposite-frequency matrix is its complex conjugate. Thus the standard Hermitian condition holds. Conversely a unitary over $K$ supplies a rational operator on that order by taking the conjugate matrices at all conjugate frequencies. Fourier inversion is fixed by Galois conjugation, and the resulting operator preserves the dot product.

Suppose that reversal of the final digit acts as an isometry preserving $V_0$, fixing the active labels and conjugating $T$ to $T^{-1}$. It acts on these copies by $J$. For each uncovered mixed order $d$ such that $q^j\equiv-1\pmod d$ for some $j$, Theorem 2 forces $T$ to be the identity on that order. Simultaneous negation of the active labels would exchange opposite frequencies and give a different, semilinear condition.

Let $U$ be a set of active primes for which the orders of $q$ have a common positive 2-adic valuation. For any product $d$ of two or more members, half the least common multiple of the local orders is an odd multiple of half each order. Hence $q$ raised to that exponent is minus one modulo $d$. The total number of these frequencies is

$$
 W_U=\prod_{p\in U}p-1-\sum_{p\in U}(p-1).
$$

If even one frequency of order $d$ occurs in the complementary space, all $\varphi(d)$ of them occur by rational conjugacy. Thus at most $r-r_0$ of the displayed frequencies can be covered. Write $u_{a,x}$ for the coordinate unit at digit $a\ne0$ and label $x$. For any two distinct nonzero digits $a,b$ and any integer $i$ we obtain

$$
 \|T^i u_{a,x}-u_{b,x}\|^2
 \ge \frac2D\max\{0,W_U-(r-r_0)\}. \tag{7}
$$

Indeed the coordinate units have squared projection $1/D$ on each normalized active frequency in their respective slices. On every uncovered order counted here the two projections remain orthogonal after applying $T^i$, giving the asserted contribution.

### Arithmetic supply of common orders

Let $N$ be an odd squarefree product of at least four primes with $N/p\equiv1\pmod p$ and $p-1\mid N-1$ at every factor. Let $b>0$ be the number of its prime factors congruent to three modulo four. Then $b\ge4$. If all factors are three modulo four this follows from the size assumption. Otherwise a shift gives $N\equiv1\pmod4$, so $b$ is even. Multiplying the Legendre symbols of the cofactor congruences and using quadratic reciprocity gives $(-1)^{\binom b2}=1$, hence $4\mid b$.

On those $b$ primes orient the edge from $q$ to $p$ if $q$ is a nonsquare modulo $p$. Each pair has exactly one orientation by quadratic reciprocity. At most three vertices have outdegree at most one, because any $t$ such vertices would satisfy $t(t-1)/2\le t$. Thus at least $b-3$ choices of the final prime $q$ have two or more outgoing neighbors. At each neighbor the order of $q$ has 2-adic valuation one by Euler's criterion and $p\equiv3\pmod4$. Taking $D=N/q$ and $U$ the outgoing neighbors in (7) gives a positive lower bound when $r=r_0$.

This last application assumes the specified rational representation and its covariance under the reflection. The arithmetic congruences alone do not produce that action or require an exact coordinate transition. They give no contradiction to the existence of such an integer $N$.

---

Prepared with substantial AI assistance in the mathematics, writing, and internal checks. This preprint has not undergone independent human peer review. The [formal index](../lean/README.md) describes the scope of the Lean proofs.
