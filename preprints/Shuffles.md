# Mixed-radix shuffles, integral projections and fixed-site tests

**Muad’Dib** · 28 December 2026 · Preprint v1


**Abstract.** For a squarefree composite $N$ we compare two readings of a site $x$ on the interval from $0$ to $N-1$. One reads $x$ modulo each prime divisor $p$ and the other records the interval of length $N/p$ containing $x$. We construct a rational matrix whose integral powers are exactly its idempotent powers. The matrix itself is integral precisely when $N/p$ is one modulo $p$ for every $p$. At an odd prime a single fiber of a circle-valued discrepancy detects this congruence together with $p-1\mid N-1$. We compute the intersection of the residue space with its shuffled copy over arbitrary abelian groups, and the saturation index of the integral sum. On a support satisfying the Agoh–Giuga conditions, two short products of shuffles can agree on the full fixed set of a prime shuffle while their normalized count matrices differ by rank at least $(p-1)/2$. A separate theorem on normal sets bounds the reciprocal sum of exceptions by $1/2$. Finally, we determine the least energy defect for extending the integral form on interval functions to the entire grid. These comparisons do not resolve the Agoh–Giuga conjecture.

## 1. The two readings of a site

Let $N$ be a squarefree composite, $S$ the set of its prime divisors, and

$$
 k=|S|,\qquad M=N-1,\qquad e_p=N/p,\qquad
 n=1+\sum_{p\in S}(p-1).
$$

On the sites $0\le x\le M$ let $[x]_d$ denote the least nonnegative residue modulo $d$, and put

$$
 l_p(x)=[x]_p,\qquad d_p(x)=\lfloor x/e_p\rfloor .
$$

Both readings have $p$ values, each occurring $e_p$ times. We use the terms **weak row** and **shift** for the respective conditions

$$
 e_p\equiv1\pmod p,\qquad p-1\mid M. \tag{1}
$$

Define the rational number $m=\sum_{p\in S}1/p-1/N$. Multiplying by $N$ and reducing at each prime shows that $m$ is integral exactly when every weak row holds. In that case $m\ge1$. We refer to the case where both conditions in (1) hold for all primes in $S$ as the full system.

The connection to the power sum is elementary. Modulo $p$ the sum of $x^M$ over all sites equals $-e_p$ if $p-1\mid M$ and zero otherwise, by summing powers in the multiplicative group of the field. Thus the full system is equivalent, on the present domain, to

$$
 \sum_{x=0}^{N-1}x^{N-1}\equiv-1\pmod N.
$$

The shifts force $N$ to be odd, since any odd prime factor has an even predecessor. They also imply that $S$ is **normal**, meaning that no member divides the predecessor of another. For the role of normal sets in this problem see [Borwein, Borwein, Borwein and Girgensohn, §2](https://www.math.stonybrook.edu/~moira/mat331-spr10/papers/1996%20BorweinGiuga%27s%20Conjecture%20on%20Primality.pdf).

### Rectangular transposition

For $a\mid N$ write $b=N/a$. The shuffle

$$
 R_a(bj+t)=at+j,\qquad 0\le j<a,\quad 0\le t<b
$$

transposes an $a$ by $b$ rectangle. It fixes $M$ and acts on the first $M$ sites by multiplication by $a$ modulo $M$. Indeed $a(bj+t)=Nj+at\equiv j+at\pmod M$, and only the last site has image $M$. Thus these permutations commute, $R_b=R_a^{-1}$, and $R_a$ is the product of the $R_p$ for $p\mid a$. In particular the product over $S$ is the identity. We have $l_p\circ R_p=d_p$.

The trace formula for a rectangular commutation matrix is given by [Magnus and Neudecker, Theorem 3.1(v)](https://www.janmagnus.nl/papers/JRM005.pdf). In our notation the number of fixed sites of $R_p$ is

$$
     1+\gcd(p-1,e_p-1)=1+\gcd(p-1,M).
$$

This also follows by counting solutions of $(p-1)x=0$ modulo $M$ and restoring the last site. There are exactly $p$ fixed sites if and only if the shift holds. They are then $jh_p$ for $0\le j<p$, where

$$
 h_p=\frac{M}{p-1}=1+\frac{p(e_p-1)}{p-1}.
$$

The weak row is equivalent in this case to $h_p\equiv1\pmod{p^2}$. Section 4 recovers both rows from a fiber condition without first assuming that the fixed set is maximal.

## 2. Integral powers of the mixed incidence matrix

Use brackets for indicators and define two $N$ by $N$ matrices

$$
 X_{xy}=\sum_p[l_p(x)=l_p(y)]-m,\qquad
 E_{xy}=\sum_p[d_p(x)=l_p(y)]-m .
$$

Both matrices have row and column sums one. Let $V$ be the rational span of constants and functions of one residue digit, and $W$ the analogous space for interval digits. Write $V_{\mathbb Z}=V\cap\mathbb Z^N$ and similarly for $W$.

**Theorem 1.** The matrix $E$ has image $W$, kernel $V^\perp$ and rank $n$. On $W$ it has order

$$
 b_0=\operatorname{lcm}_{p\in S}
 \operatorname{ord}_p(e_p).
$$

For each positive integer $j$ the following three assertions are equivalent.

1. Every entry of $E^j$ is an integer.
2. $E^j$ is idempotent.
3. $b_0\mid j$.

Consequently under all the shifts, $E^M$ is an integral projection onto $W$ along $V^\perp$. The single step $E$ is this projection exactly when all weak rows hold.

### A digit calculation

For lists on the $p$ digits define $L_p f=f\circ l_p$ and $D_p f=f\circ d_p$. Use counting inner products. A centered list has sum zero. Write $L_p^{\ast},D_p^{\ast}$ for the adjoints when the list domains are restricted to centered lists. Thus $L_p^{\ast}$ takes residue sums and then subtracts their mean. With $J$ the all-ones matrix of size $N$,

$$
 X=J/N+\sum_p L_pL_p^{\ast},\qquad E=J/N+\sum_p D_p L_p^{\ast} .
$$

Indeed centering subtracts $1/p$ from each equality indicator. If $p\ne q$ then $L_q^{\ast}D_p=0$ on centered lists, since a $p$-interval has length divisible by $q$.

Let $U$ send the digit basis vector at $i$ to the one at $i+1$ modulo $p$, and let $P_t$ send it to the one at $ti$ for $p\nmid t$. For a positive integer $t$ coprime to $p$ put

$$
 A_t=(I+U+\cdots+U^{t-1})P_t.
$$

The column at $i$ counts a run of length $t$ starting at $ti$ modulo $p$. This is the transpose of the adjacency matrix, with multiplicities, of a generalized de Bruijn digraph. The telescoping difference is related to the Laplacian calculation of [Chan, Hollmann and Pasechnik, pp. 4–5](https://arxiv.org/pdf/1405.0113). The intertwining and multiplier representation also appear explicitly in [Monte Brocco, Theorem 8.1 and Corollary 8.2](https://www.academia.edu/172079779/Integral_and_Metric_Structure_of_Generalized_de_Bruijn_Adjacency_Matrices_GCD_Kronecker_Reduction_Smith_Form_Lattices_Minors_and_Singular_Values).

The identity $P_tU=U^tP_t$ gives $(I-U)A_t=P_t(I-U)$. On centered rational lists $I-U$ is invertible, hence

$$
 A_t=(I-U)^{-1}P_t(I-U). \tag{2}
$$

The restriction in (2) depends only on $t$ modulo $p$. The full run at $t=e_p$ gives $L_p^{\ast}D_p$ on the centered lists. Equivalently, discard the complete cycles and keep the last $[e_p]_p$ entries in each run.

### Proof of Theorem 1

The centered residue spaces are mutually orthogonal by the Chinese remainder theorem, so $\dim V=n$. The interior interval breakpoints $ie_p$, $1\le i<p$, are all distinct since the fractions $i/p$ are reduced. Their prefix indicators and the constant give a basis of $W$, which is exactly the space of functions constant on the $n$ consecutive intervals cut out by these breakpoints. Hence its centered digit subspaces are independent as well.

In the direct sum of these subspaces and the constants, the restriction $E|_W$ consists of the blocks (2) for $t=e_p$ and the identity on the constants. Every block is invertible. Multiplication of the digits acts faithfully on the centered lists since it also fixes the constant line. Thus the order is $b_0$. The formula for $E$ puts its image in $W$ and annihilates $V^\perp$. The dimensions and invertibility on $W$ give both asserted equalities and a direct sum of the image and the kernel. This proves the equivalence of the second and third conditions.

For integrality, put $t_p=[e_p^{j-1}]_p$. Multiplication of the centered blocks gives

$$
 E^j=J/N+\sum_p D_p A_{t_p} L_p^{\ast} .
$$

The $p$th term has integral entries minus $t_p/p$ because the run matrix has every row sum $t_p$. Thus the common fractional offset vanishes exactly when

$$
 \sum_p t_p e_p\equiv1\pmod N.
$$

Reduction at $p$ gives $e_p^j\equiv1\pmod p$, proving the remaining equivalence. Under the shifts each local order divides $M$ by Fermat's theorem. This finishes the proof.

### The two integral lattices

Assume every weak row holds. Equation (2) makes each centered incidence block the identity. Thus $X$ sends each indicator of $d_p=i$ to the indicator of $l_p=i$, using also preservation of constants. These indicators generate the integral lattices on the two sides. For $W$ take successive differences of prefixes. For $V$ subtract the value at the all-zero digit tuple and vary one coordinate at a time, obtaining integral increments. Consequently $X$ gives an integral isomorphism $W_{\mathbb Z}\to V_{\mathbb Z}$.

The symmetric form $Q(f,g)=\langle f,Xg\rangle$ is positive definite and unimodular on $W_{\mathbb Z}$. For centered lists $f_p,g_p$,

$$
 Q\left(u+\sum_p D_pf_p,v+\sum_p D_pg_p\right)
 =Nuv+\sum_p\langle f_p,g_p\rangle. \tag{3}
$$

Use the integral basis consisting of the constant one and the indicators of nonzero values on each interval digit. These exchange integrally with the prefix basis. Removing means is a determinant-one rational shear, giving the constant block $N$ and, for each $p$, the block $I-J_{p-1}/p$ with $J_{p-1}$ all ones. Its determinant is $1/p$. Hence the full determinant is $N/\prod p=1$.

This form has no nonzero integral vector of squared norm one. Centering a nonconstant integral list costs at least $(p-1)/p$ in squared norm. Indeed the centered sum of squares is $1/p$ times the sum of squared differences over unordered pairs, and at least $p-1$ pairs differ. Two nonconstant lists therefore cost at least $1/2+2/3>1$. For one varying digit, absorb the integer constant into its list. A nonzero sum costs at least $N/p^2$ on the mean line, giving total at least $1+(e_p-1)/p$. With sum zero a nonzero integral list costs at least two. A nonzero integral constant costs at least $N$.

To see the interpolation explicitly, let $0=b_0'<\cdots<b_n'=N$ be the sorted endpoints and $I_i=[b_i',b_{i+1}')$ for $0\le i<n$. Let $y_i$ have residue digits $d_p(b_i')$. The tuples are distinct since every interval boundary increases at least one digit. The row of $E$ at $b_i'$ is the row of $X$ at $y_i$. Applying $E$ to the interval indicator of $I_j$ gives

$$
 \sum_{x\in I_j}X_{y_i,x}=[i=j].
$$

Thus $X\mathbf1_{I_j}$ is the unique interpolant in $V$ with these values. It takes only $-1,0,1$ because a prefix at $te_p$ maps to the indicator of $l_p<t$, and an interval indicator is the difference of two prefixes. The constant prefixes at the endpoints obey the same rule.

The projection is generally far from orthogonal for the original counting inner product. For instance $E_{11}=-m<0$ since $e_p>1$ for every factor.

## 3. The intersection of two residue spaces

For an abelian group $G$ let $V(G)$ consist of the functions on the sites with values in $G$ that are a constant plus a sum of functions of individual residue digits. A subscript zero means that the value at the site zero is zero. Such functions may be written with each digit list zero at its zero digit, by subtracting the initial value in each list. Write $R_a^{\ast}f=f\circ R_a$.

**Theorem 2.** Let $N=ab$ with $a,b>1$ and $b\ge n$. Then

$$
 (V(G)\cap R_a^{\ast}V(G))_0=
 \begin{cases}
  \{x\mapsto xc:c\in G,\ bc=0\}, & a\text{ prime},\\
  0, & a\text{ composite}.
 \end{cases} \tag{4}
$$

In particular, over $\mathbb Q$ the intersection consists only of constants. For the integer module

$$
 L=V_{\mathbb Z}+R_a^{\ast}V_{\mathbb Z},
$$

write $L^{\mathrm{sat}}=(\mathbb Q L)\cap\mathbb Z^N$. Then $L^{\mathrm{sat}}/L$ is cyclic of order $b$ for prime $a$ and trivial for composite $a$. If $a\ge n$ instead, use the theorem with $a,b$ interchanged and pull back by the inverse shuffle.

### Proof

We use a periodic continuation principle. The underlying length $1+\sum_p(p-1)$ for distinct prime periods is the one in [Zhi-Wei Sun's local-global theorem for periodic maps](https://arxiv.org/abs/math/0404137). Here there is a direct recurrence proof. On sequences let $Z$ act by the forward shift. The monic polynomial

$$
 (Z-1)\prod_{p\in S}(1+Z+\cdots+Z^{p-1})
$$

is divisible by every $Z^p-1$ and kills every sum of lists with those periods, including a constant. Its degree is $n$. If the first $n$ terms vanish, each further term is zero by the recurrence. This works in an arbitrary abelian group because the recurrence uses integer multiples and its leading coefficient is one.

Suppose $g=R_a^{\ast} f$ with both functions normalized at zero, and write their normalized digit lists as $g_p,f_p$. Taking $j=0$ in $R_a(bj+t)$ gives

$$
 \sum_{p\mid N} g_p(t)=\sum_{q\mid b}f_q(at)
 \qquad(0\le t<b),
$$

where list arguments are reduced modulo the corresponding prime. This identity continues to every nonnegative $t$. Independent variation of residues shows $g_p=0$ for $p\mid a$ and $g_q(t)=f_q(at)$ for $q\mid b$.

For general $0\le j<a$, use $g_q(bj+t)=f_q(at)$ when $q\mid b$. The equation becomes

$$
 \sum_{p\mid a} f_p(j)
 +\sum_{q\mid b}\big(f_q(at+j)-f_q(at)\big)=0.
$$

For each such $j$ the same recurrence extends this equality to every $t$. Since $a$ is a unit modulo $b$, each difference in the second sum is constant as its own digit varies. Taking $j=1$ gives $f_q(t)=t c_q$ with $q c_q=0$. Put $c=\sum_{q\mid b} c_q$, so $bc=0$. The remaining equation is

$$
 \sum_{p\mid a} f_p(j)=-jc\qquad(0\le j<a). \tag{5}
$$

If $a$ is composite, take the cyclic forward difference in $j$ modulo $a$. The right side is $-c+ac[j=a-1]$. The left side is still a sum of single-digit functions. Its alternating sum on any two-by-two rectangle of distinct digit coordinates is zero. Choose two primes of $a$ and a rectangle having $a-1$ at exactly one corner. The alternating sum therefore forces $ac=0$. As $a,b$ are coprime, $c=0$ and $g(x)=x(ac)=0$.

For prime $a$ the single list in (5) can realize the right side and $g(x)=x(ac)$. Multiplication by $a$ is invertible on elements killed by $b$. Explicitly, given $bc'=0$, take $g(x)=xc'$ and $f(y)=\lfloor y/a\rfloor c'$. The first is additive across digits by the Chinese remainder theorem. The second equals $(y-[y]_a)a^{-1}c'$ with the inverse taken modulo $b$, hence is in $V(G)$. The shuffle gives $f(R_a(bj+t))=tc'=g(bj+t)$. This proves (4).

For the saturation assertion, subtract evaluation at zero to remove the common integral constant summand. Every normalized element of $L^{\mathrm{sat}}$ has a unique expression $g-R_a^{\ast}f$ with normalized rational digit sums $g,f$ by (4) over $\mathbb Q$. Because the difference is integral, reduction modulo one gives the same phase for $g$ and $R_a^{\ast} f$. This defines a homomorphism into the intersection in (4) with $G=\mathbb Q/\mathbb Z$. Its kernel is precisely the normalized integral sum, and it is surjective by lifting the two families of digit lists to rational ones. The $b$-torsion of $\mathbb Q/\mathbb Z$ is cyclic of order $b$, proving the result.

### Which orientation is available?

Under the full system, the largest prime $P$ satisfies $P(P-1)\mid e_P-1$ and $e_P>1$. Therefore $P^3<2N$. Also $k\ge9$ since the first eight odd primes have reciprocal sum $111429982/111546435<1$. The product of the first nine odd primes is $3234846615>18^6$, and each next prime exceeds $(1+1/9)^6$. Thus $N>(2k)^6$ by induction. It follows that

$$
 n\le kP<2kN^{1/3}<\sqrt N .
$$

For every proper nontrivial factorization at least one orientation therefore meets the size threshold. In particular for $a=p$ prime we have $e_p>\sqrt N$. The integral saturation defect is then cyclic of order $e_p$. For a factorization into two composite blocks the sum is already saturated. Under the full system these conclusions also describe the sum of $XW_{\mathbb Z}$ and its shuffle.

## 4. Detecting both arithmetic rows on a single fiber

Fix an odd prime $p\mid N$, put $e=e_p$, $s=p-1$, and use the two phases

$$
 \xi_p(x)=x/e\bmod1,\qquad
 \eta_p(x)=\lfloor x/p\rfloor/e\bmod1 .
$$

As in the converse in Section 3, these are in $V(\mathbb Q/\mathbb Z)$ and $\xi_p=R_p^{\ast}\eta_p$. When $e\ge n$ this gives a generator of the normalized intersection. Now compare the phases **at the same site**, before pulling back. Their difference is $\rho_p(x)/e\bmod1$, with

$$
 \rho_p(x)=[x-\lfloor x/p\rfloor]_e.
$$

Every fixed point has discrepancy zero since $\xi_p=\eta_p\circ R_p$.

**Theorem 3.** Both conditions in (1) hold at $p$ if and only if there exists a fiber of $\rho_p$ containing one site $x_j$ of each residue $j=0,\ldots,p-1$ modulo $p$ such that all the integers $x_j-j$ agree modulo $p^2$. This fiber is then unique. We call it a straight fiber. It has value zero and consists exactly of the fixed sites $jh_p$. The conclusion does not require $e\ge n$.

**Proof.** Write $x_j=p b_j+j$ with $0\le b_j<e$. A common value $t$ requires

$$
 s b_j+j\equiv t\pmod e.
$$

Subtract the equations at neighboring indices to obtain $\gcd(s,e)=1$. Each $b_j$ is therefore unique. Let $1\le c<e$ solve $sc\equiv-1\pmod e$ and put $H=1+pc$. The successive steps in $x_j$ are $H$ or $H-N$. Also

$$
 sH+1=p(1+sc)=m'N,\qquad 1\le m'<s ,
$$

since $0<H<N$ and $s>1$. The two possible steps differ modulo $p^2$ by squarefreeness. The hypothesis on $x_j-j$ requires every step to be one modulo $p^2$, so the same step must occur throughout. All steps cannot be negative since $s(N-H)=(s-m')N+1>N-1$. Increasing steps require $sH\le N-1$, hence $m'=1$, $H=M/s$ and $x_0=0$. This proves the shift. Now $H-1=p(e-1)/s$ is divisible by $p^2$ exactly when $p\mid e-1$.

Conversely the two rows give $e=1+psu$ and $h_p=1+p^2u$ for a positive integer $u$. At $x_j=jh_p$ we have $b_j=jpu$ and $s b_j+j=je$, verifying both the fiber condition and the second digit. These are precisely the fixed sites.

With the shift alone the same calculation with $e=1+sc$ and $h_p=1+pc$ identifies the zero fiber with the fixed sites. When both rows hold, every other fiber gives exactly two different residues of $x_j-j$ modulo $p^2$. The increasing progression of step $h_p$ has total span $M$, so starting at any nonzero $x_0$ forces exactly one wrap modulo $N$. This changes the residue of $x_j-j$ by $-N\bmod p^2$ and leaves it constant between wraps.

### Independence of the discrepancies

Although the product of all the prime shuffles is the identity, the circle-valued differences $\delta_p=\xi_p-\eta_p$ generate a direct sum of cyclic groups of orders $e_p$, even modulo the constant functions. This statement also applies at $p=2$. Indeed

$$
 \delta_p(x)-\delta_p(x-1)
 =\frac{1-[p\mid x]}{e_p}\pmod1
 \qquad(1\le x<N).
$$

In any constant integral linear combination, subtracting the first differences at $x=1$ and $x=q$ isolates the coefficient at $q$ divided by $e_q$. Each coefficient must therefore be divisible by its corresponding cofactor, which also suffices. No assertion that the joint discrepancies fill the full product group is required.

## 5. Short products with the same fixed-site action

A fixed-site reading of a shuffle gives less information than its action on the whole interval. We quantify the difference using a matrix on one digit. For $p\in S$ and $Q\mid e_p$, put $T=e_p/Q$. The pullback $U_Q$ on functions of the sites is $U_Q f=f\circ R_Q$. In this section $L_p,D_p$ are the full indicator matrices on all $p$ digit values, and the transpose $L_p^\top$ takes full residue sums. Define

$$
 C_Q=Q^{-1}L_p^\top U_QD_p. \tag{6}
$$

The division by $Q$ removes an actual repetition. To see it, write each site uniquely as

$$
 x=pTj+Ti+u,\qquad 0\le j<Q,\quad 0\le i<p,\quad 0\le u<T.
$$

Then $R_Qx=e_p i+Qu+j$ with $0\le Qu+j<e_p$. Its interval digit is $i$ and the original residue digit is $[Ti+u]_p$. Therefore

$$
 (C_Q)_{a i}=\#\{0\le u<T:[Ti+u]_p=a\}.
$$

In particular $C_Q$ is integral with row and column sums $T$. In other words, $C_Q$ is the run matrix $A_T$ of Section 2. At fixed $i$, every other residue coordinate is uniform. For a prime dividing $Q$, vary $j$ using the invertibility of $pT$ there. For a prime dividing $T$, vary $u$. The formula for $E$ consequently gives on centered lists

$$
 E U_Q D_p=Q D_p C_Q . \tag{7}
$$

If the weak row at $p$ holds, then $T\equiv Q^{-1}\pmod p$. Thus (2) identifies the centered matrices with the multiplication permutations by the inverse words, in one common change of basis. In particular $C_A C_B=C_{AB}$ on centered lists when $A$ and $B$ are coprime divisors of $e_p$. The factor $Q$ in (7) cannot be dropped from the unnormalized action.

### The arithmetic input

We use the reciprocal-sum bound in the [companion paper on normal sets](Normal.md). In a finite normal set $S$ of at least three odd primes, let $p$ be exceptional if all pairs of products $A,B$ of at most two distinct members of $S\setminus\{p\}$ satisfy

$$
 A\equiv B\pmod{p-1}\quad\Longrightarrow\quad
 A\equiv B\pmod p .
$$

The empty product is allowed. The sum of $1/p$ over exceptional primes is strictly below $1/2$. This is the only result we use without proof beyond standard elementary facts. To see the source of the restriction, suppose $p$ has $j$ smaller labels. The products of zero, one or two distinct smaller labels are different integers in $[1,p(p-1))$ by unique factorization. At an exceptional $p$ they are distinct modulo $p-1$ since an agreement would also hold modulo $p$ and hence modulo $p(p-1)$. They are all units modulo $p-1$. Thus $1+j+\binom j2\le\varphi(p-1)$. The cited result includes the estimates for the first few exceptional primes that yield the stated reciprocal bound.

**Theorem 4.** Under the full system there is a subset of $S$ of reciprocal sum greater than $m-1/2+1/N$ such that each prime $p$ in this subset admits two coprime divisors $A,B$ of $e_p$ with the following properties.

* Each divisor is a product of at most two different primes, allowing 1.
* $R_A$ and $R_B$ agree pointwise on all $p$ fixed sites of $R_p$.
* The rank of $C_A-C_B$ on centered rational $p$-lists is at least $(p-1)/2$.
* For every integral $p$-list $f$ with total prime to $p$, the two outputs $C_A f$ and $C_B f$ differ even modulo $p$ and up to addition of a constant list.

The pair of divisors may depend on $p$.

**Proof.** Normality and the reciprocal sum $m+1/N$ allow us to take the nonexceptional primes. At such a prime choose $A,B$ with

$$
 A\equiv B\pmod{p-1},\qquad A\not\equiv B\pmod p.
$$

Cancel any common factors, which are units at both moduli by normality and the omission of $p$. The shuffles fix both endpoints. On the interior sites $jM/(p-1)$ their actions agree because $A-B$ is divisible by $p-1$.

On centered lists (2) reduces the rank calculation to a difference of two permutations. The relative multiplication permutation has order $o=\operatorname{ord}_p(A/B)>1$ on each orbit off zero. Its fixed space on all lists has dimension $1+(p-1)/o$, by taking constants on its cycles. The zero-sum subspace removes one dimension from this fixed space, giving

$$
 \operatorname{rank}(C_A-C_B)=(p-1)(1-1/o)\ge(p-1)/2.
$$

For the integral test the sum of the entries of $(C_A-C_B)f$ equals

$$
 (e_p/A-e_p/B)\sum_{j=0}^{p-1}f(j).
$$

It is nonzero modulo $p$ by the chosen residues and squarefreeness. Any constant list has total zero modulo $p$. This last comparison needs no inverse of $I-U$ over the finite field, where the rational conjugacy argument would be unsuitable.

For a normal support without the full system, the difference in the ranks and residues still follows for each such collision. The relative ratio of the run lengths remains $B/A$ modulo $p$, and both words agree even on the smaller set of fixed sites of spacing $M/\gcd(p-1,M)$. The full system makes the fixed count maximal, gives the projection in Section 2 and determines the reciprocal sum used in the theorem.

### Application to integral pairings

Let $v_x$ be the columns of $X$ in the standard coordinate space, or an isometric realization of their Gram in a larger Euclidean space. Suppose a vector $u$ pairs integrally with all $v_x$ and satisfies $(u,\sum_xv_x)=1$. The following argument gives a test list for each $p$ without specifying the individual pairings in advance.

For this application assume all weak rows. In the vertex span take the indicator $b_{p,j}$ of $l_p=j$, transported by the isometry in the second case. These indicators are in the span by column differences and the constant column sum. The lists $f_p(j)=(u,b_{p,j})$ have integral differences since the indicator differences are vertex differences. Their sums are one. Thus their common fractional parts are of the form $a_p/p$ modulo one. Since

$$
 (u,v_x)=\sum_p f_p([x]_p)-m,
$$

integrality and $m\in\mathbb Z$ imply $\sum a_p/p\in\mathbb Z$. Multiplying by $N$ and reducing at each prime gives $p\mid a_p$. Each $f_p$ is therefore integral of sum one. The operators from Theorem 4 distinguish this list even after either output is shifted by an arbitrary constant modulo $p$.

## 6. An exact obstruction to an invariant extension of the form

Assume $N$ is odd and every weak row holds. Only the fixed-site interpretation below uses the shifts. Write $U_p f=f\circ R_p$ and return to the form $Q$ in (3). Let $G$ be any integral symmetric positive semidefinite form on $\mathbb Z^N$ whose extension to the reals restricts on $W$ to $Q$. Put

$$
 r(x)=x-M/2,\qquad b_p(x)=d_p(x)-(p-1)/2.
$$

Here $b_p$ is the centered interval digit and $\|u\|_G^2=G(u,u)$. The vector $r$ is integral by oddness.

**Theorem 5.** For all such $G$ one has the sharp inequality

$$
 \sum_{p\in S}\frac{\|U_p r\|_G^2}{p^2}
 -(k-1)\|r\|_G^2\ \ge\sum_{p\in S}\frac{p^2-1}{12p}. \tag{8}
$$

Equality is attained by $G(f,g)=Q(Ef,Eg)$. In particular no such extension preserves even the squared norm of $r$ under all the prime shuffles.

**Proof.** From the shuffle rule $R_p x=px-Md_p(x)$, including at $x=M$, and the average of $r$ on each residue class,

$$
 U_p r=p r-M b_p,\qquad Er=\sum_p e_p b_p.
$$

Indeed the average on $l_p=j$ is $j+p(e_p-1)/2-M/2=j-(p-1)/2$. By (3) the vectors $M b_p/p$ are mutually orthogonal in $G$. They sum to $(M/N)Er$. Expanding the squares gives the exact identity

$$
 \sum_p\frac{\|U_p r\|_G^2}{p^2}-(k-1)\|r\|_G^2
 =\|r-(M/N)Er\|_G^2. \tag{9}
$$

The functional $f\mapsto G(r,f)$ on $W_{\mathbb Z}$ is integral. Unimodularity gives a unique $w\in W_{\mathbb Z}$ representing this functional under $Q$. Therefore $r-w$ is orthogonal to $W$, and

$$
 \|r-(M/N)Er\|_G^2\ge\|(w-Er)+Er/N\|_Q^2 .
$$

The first term inside the last norm is an integral combination of the interval basis. On the centered $p$-space the contribution is the centered sum of squares of a list of the form $j/p+n_j$ with $n_j\in\mathbb Z$. After multiplication by $p$ the entries are distinct integers. In increasing order the gap between entries in positions $i$ and $j$ is at least $|i-j|$. By the pair-difference formula consecutive integers minimize the cost. After dividing by $p^2$ this gives

$$
 p^{-2}\sum_{j=0}^{p-1}\left(j-\frac{p-1}{2}\right)^2
 =\frac{p^2-1}{12p}.
$$

The constant part makes a nonnegative contribution. For the extension via $E$, the vector $r-Er$ is null and $w=Er$. Each block attains the minimum with zero mean, proving sharpness.

If every norm were preserved, the left side of (9) would be $(\sum_p p^{-2}-k+1)\|r\|_G^2\le0$. This contradicts (8). In fact even a real positive semidefinite extension cannot preserve the norm under all the shuffles. The coefficient is strictly negative because $k\ge2$ and every prime is odd. Then (9) would force $r$ and all $U_p r$ to be null, hence also every $b_p$, contrary to (3).

Under the shifts, the sum of squared values of $r$ on the fixed sites of $R_p$ is $h_p^2p(p^2-1)/12$ by their exact spacing. The ordinary dot product preserves $r$'s norm under every shuffle, but its squared norm on $b_p$ is $e_p p(p^2-1)/12$, whereas (3) gives $p(p^2-1)/12$. The fixed-site calculation alone does not identify these two forms.

## 7. Examples and limits

At $N=561=3\cdot11\cdot17$ the three shift spacings are $280,56,35$. The weak row at 3 holds since $187\equiv1\pmod3$. Its straight fiber is $\{0,280,560\}$. At 11 the cofactor is $51\equiv7\pmod{11}$, so this shift does not give the weak row. For $p=3$ the empty product and $11$ agree on the three fixed sites. Yet the count matrices in (6) are

$$
 C_1=\begin{pmatrix}63&62&62\\62&63&62\\62&62&63\end{pmatrix},
 \qquad
 C_{11}=\begin{pmatrix}6&6&5\\6&5&6\\5&6&6\end{pmatrix}.
$$

Their column sums are $187$ and $17$, distinct modulo three. At $N=595=5\cdot7\cdot17$ the weak row at $17$ holds since $35\equiv1\pmod{17}$, but $16\nmid594$. Theorem 3 rules out a straight fiber there. At $N=30$ all weak rows hold with $m=1$, and the shifts at 3 and 5 both fail.

The examples separate the uses of the two arithmetic conditions. The interval projection organizes the weak rows into one integral comparison. The fixed-site tests record the shifts and the extra congruence of the spacings. Theorem 4 shows that identical actions at fixed sites cannot in general determine the normalized count operators. Theorem 5 excludes an invariant extension of a specific positive form. An arithmetic contradiction would require a further implication from (1), such as equality of those normalized operators or invariance of that form. The two congruences have not been shown to force either implication.

---

Prepared with substantial AI assistance in the mathematics, writing, and internal checks. This preprint has not undergone independent human peer review. The [formal index](../lean/README.md) describes the scope of the Lean proofs.
