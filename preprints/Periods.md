# Sharp trace inequalities for cyclotomic periods with prescribed local coefficients

**Muad’Dib** · 28 December 2026 · Preprint v1


**Abstract.** For an odd squarefree composite integer $N$, we construct a totally real abelian field of degree $N$ and impose a local condition on one algebraic integer at every place above every prime dividing $N$. We determine all possible traces and the exact minimum of the mean square at each trace. The minimizers at a fixed trace form one Galois orbit. After adding scalar tests, trace $N$ is attainable precisely when the power-sum congruence in the Agoh–Giuga problem holds. In that case a natural cyclotomic power sum has the correct trace and supplies all the required local coefficients after separate relative traces, yet fails the simultaneous test. We also compute the minimum with stronger local precision at any chosen set of primes and no prescribed global trace. Strengthening the condition at even one prime raises the minimum above the arithmetic index.

## 1. The trace problem

Let $N$ be an odd squarefree composite, $S$ its set of prime divisors, and $k=|S|$. Put

$$
 e_p=\frac Np,\qquad D=\sum_{p\in S}e_p,\qquad
 s=\sum_{p\in S}\frac1p,\qquad s_2=\sum_{p\in S}\frac1{p^2}.
$$

For each $p\in S$ let $\zeta_{p^2}$ be a primitive root of order $p^2$ and let $K_p$ be the unique degree-$p$ subfield of $\mathbb Q(\zeta_{p^2})$. The field $K$ is the compositum of the $K_p$. Section 2 gives the construction and verifies that $K$ is totally real of degree $N$. Write $\operatorname{Tr}$ for the trace from $K$ to $\mathbb Q$. Use the mean square

$$
 \mathcal E(y)=\frac{\operatorname{Tr}(y^2)}{N^3}
 =\frac1N\sum_{\tau:K\hookrightarrow\mathbb R}
                \left(\frac{\tau(y)}N\right)^2 .
$$

For an algebraic integer $y\in K$, consider the following tests on the **same element** at all indicated places, with $v(p)=1$ at $v\mid p$.

$$
 v(y^p+N)>1
 \qquad(p\in S,\ v\mid p).
 \tag{1}
$$

A stronger family includes an integer parameter $a$.

$$
 v\big((ay)^p+Na^N\big)>1
 \qquad(p\in S,\ v\mid p,\ a\in\mathbb Z).
 \tag{2}
$$

**Theorem 1.** Among the algebraic integers satisfying (1), the values of $T=\operatorname{Tr}(y)/N$ are exactly $D+N\mathbb Z$. At each such $T$ the minimum is

$$
           \min\mathcal E(y)=\left(\frac TN\right)^2+s-s_2 .
 \tag{3}
$$

The minimizers form one Galois orbit. Condition (2) is equivalent to (1) together with $p-1\mid N-1$ for every $p\in S$.

**Corollary 2.** There exists an algebraic integer satisfying (2) with trace $N$ if and only if

$$
                 \sum_{x=0}^{N-1}x^{N-1}\equiv-1\pmod N.
 \tag{4}
$$

In this case $m=(D-1)/N$ is a positive integer. The minimum at trace $N$ lies strictly between $m-1/4$ and $m$ and equals

$$
                 m+\frac1N+\frac1{N^2}-s_2 .
 \tag{5}
$$

To deduce the corollary, trace $N$ means $T=1$. Since $D\equiv e_p\pmod p$, the trace criterion is precisely $e_p\equiv1\pmod p$ for all $p$. To compare with (4), each residue occurs $e_p$ times modulo $p$. The multiplicative group of a finite field is cyclic. Indeed, an abelian group of finite exponent contains an element of that order by combining the maximal prime-power orders, and the roots of a polynomial over a field are bounded in number by its degree. Applied to $X^d-1$ for the exponent $d$, this gives the claim. Summing the powers over the nonzero field elements gives $-1$ if $p-1\mid N-1$ and zero otherwise, by the geometric sum in a cyclic group. Thus (4) requires both divisibilities at each prime, and the converse follows by squarefreeness. In fact a composite satisfying (4) must be squarefree by $e_p\equiv1\pmod p$, and then must be odd since an odd prime factor has even predecessor.

Since $D>1$, the index $m$ is positive. Substitution of $s=m+1/N$ into (3) gives (5). For the two strict bounds, the least prime factor $p_0$ satisfies $p_0^2<N$ and hence

$$
 s_2\ge\frac1{N-1}>\frac1N+\frac1{N^2}.
$$

On the other side,

$$
 s_2<\sum_{j\ge1}\frac1{4j(j+1)}=\frac14
$$

by comparison with the sum over all odd integers at least three. $\square$

Theorem 1 requires neither of the arithmetic divisibilities in advance. Its proof will give an integral array whose line sums express the local conditions. In Section 5 we compare the minimizing elements with a power sum which fails the line tests. Section 6 uses the same array to solve a problem with higher local precision.

## 2. A product basis of periods

Fix a primitive $N^2$-th root of unity $\xi$ and take $\zeta_{p^2}=\xi^{e_p^2}$. Let $H_p$ be the group of solutions to $a^{p-1}=1$ in $(\mathbb Z/p^2\mathbb Z)^\times$. Each nonzero residue modulo $p$ has exactly one such lift. Indeed changing a representative by $pt$ changes its $(p-1)$st power modulo $p^2$ by $pt$ times a derivative invertible modulo $p$. The group $H_p$ contains $-1$, and $1-p$ generates the order-$p$ kernel of reduction modulo $p$, since

$$
                  (1-p)^j\equiv1-pj\pmod{p^2}.
$$

In particular $H_p$ and this cyclic kernel give a direct product decomposition of the local unit group.

We recall the degree argument for the cyclotomic fields used here. For a primitive root of order $d$, let $f$ be its monic minimal polynomial. For a prime $\ell\nmid d$, suppose that the $\ell$th power of the root had a different minimal polynomial $g$. Both $f$ and $g$ are monic integral factors of $X^d-1$ by Gauss’s lemma. Then $f$ would divide $g(X^\ell)$ over the integers by monic division. Modulo $\ell$ the latter is $g(X)^\ell$, so the two factors would have a common factor in the reduction of $X^d-1$, which is separable. Thus raising to any exponent prime to $d$ preserves the minimal polynomial. All primitive roots are conjugate, the degree is $\varphi(d)$, and the automorphisms act on the chosen root by all exponents prime to $d$, taken modulo $d$.

By the Galois correspondence the fixed field of $H_p$ is real of degree $p$. It is the only subfield of that degree, since an order-$(p-1)$ subgroup must be contained in $H_p$. The Chinese remainder theorem identifies the automorphisms of $\mathbb Q(\xi)$ with the product of the local unit groups. Fixing all the $K_p$ amounts to belonging to $\prod_p H_p$. Hence

$$
          [K:\mathbb Q]=N,\qquad
          \operatorname{Gal}(K/\mathbb Q)\simeq
                       \prod_{p\in S}\mathbb Z/p\mathbb Z .
$$

The field is totally real because complex conjugation belongs to the fixing subgroup.

For $j\in\mathbb Z/p\mathbb Z$ define

$$
       \beta_{p,j}=1+\sum_{a\in H_p}\zeta_{p^2}^{a(1-p)^j}.
$$

These are algebraic integers in $K_p$. The automorphism indexed by $1-p$ shifts their indices by one. For the field trace $\operatorname{Tr}_p$ to $\mathbb Q$ we have

$$
 \sum_j\beta_{p,j}=p,\qquad
 \operatorname{Tr}_p\beta_{p,j}=p,\qquad
 \operatorname{Tr}_p(\beta_{p,i}\beta_{p,j})=p^2[i=j].
 \tag{6}
$$

Here brackets denote an indicator. To see the first two equalities, the sum of the primitive $p^2$-th roots vanishes by subtracting the sum over multiples of $p$ from the sum over all residues. For the last equality, remove the constant ones from both periods before multiplying. Group pairs of elements of $H_p$ by the ratio $t$ of the second to the first. For each $t$, summing over the first element and over all Galois translates produces

$$
 \sum_{u\bmod p^2,\ p\nmid u}
          \zeta_{p^2}^{u((1-p)^i+t(1-p)^j)}.
$$

This vanishes unless $t=-1$, since only then is the coefficient of $u$ divisible by $p$. At $t=-1$ the sum is $p(p-1)$ for equal indices and $-p$ otherwise. Adding back the trace of one proves (6).

Let $\Omega=\prod_{p\in S}\mathbb Z/p\mathbb Z$, and write

$$
         B_x=\prod_p\beta_{p,x_p}\quad(x\in\Omega).
$$

Traces factor by the product description of the Galois group. Thus

$$
  \operatorname{Tr} B_x=N,\qquad
  \operatorname{Tr}(B_x B_y)=N^2[x=y].
 \tag{7}
$$

There are $N$ nonzero orthogonal vectors for the positive trace pairing, so they form a rational basis. We do not assume they form an integral basis of the full ring of integers. Writing $y=\sum_x c_x B_x$ gives

$$
  T=\sum_x c_x,\qquad
  \mathcal E(y)=\frac1N\sum_x c_x^2 .
 \tag{8}
$$

The automorphism indexed by $1-N$ acts on these labels by $x_p\mapsto x_p+e_p$ since $1-N\equiv(1-p)^{e_p}\pmod{p^2}$. Its permutation is transitive for every squarefree support, since each step is a unit modulo its own prime. The steps all equal one precisely when $e_p\equiv1\pmod p$ at every prime.

## 3. From valuations to integer arrays

We use all embeddings into a splitting field of $X^{N^2}-1$ over $\mathbb Q_p$ to implement the tests above $p$. They capture all the valuations in question. Indeed each embedding of $K$ extends to its containing cyclotomic field over an algebraic closure, and all local images are contained in this splitting field.

For clarity, a finite extension $F/\mathbb Q_p$ has a unique normalized absolute value. The formula

$$
          |x|_F=|\operatorname{Norm}_{F/\mathbb Q_p}(x)|_p^{1/[F:\mathbb Q_p]}
$$

is multiplicative and comparable to the maximum of the coordinate absolute values in any fixed basis. This follows by continuity and the positive minimum on the compact coordinate unit sphere, followed by scaling by powers of $p$. Compactness follows by successive extraction of subsequences with fixed residues at each precision. The comparison gives a constant times the maximum bound for a sum of any finite number of terms. Applying this to the binomial expansion of $(x+y)^n$ and taking $n$th roots gives the ultrametric inequality. Any extending absolute value is continuous by the coordinate upper bound, so the same compactness argument compares it to this one. Applying the comparison to powers gives uniqueness. Conversely, for any valuation on $K$ over $p$, the completion contains $\mathbb Q_p$ and is spanned over it by the images of a rational basis of $K$. Indeed this span is finite dimensional and closed by the same coordinate comparison, and contains the dense image of $K$. It therefore embeds into a splitting field as above. We write $v(x)=-\log_p|x|_F$, with $v(0)=+\infty$. Algebraic integers have nonnegative valuation, by their monic equations.

### A local basis with distinct valuations

Fix $p$, write $\zeta=\zeta_{p^2}$, $t=\zeta-1$, $d=p(p-1)$ and $\beta=\beta_{p,0}$. The polynomial $\Phi_{p^2}(1+X)$ has constant term $p$ and reduces modulo $p$ to $X^d$, by the geometric sum for $\Phi_{p^2}$. The root $t$ reduces to zero. Dividing the equation by $p$ shows

$$
                 v(t)=1/d,\qquad t^d/p\equiv-1
$$

in the sense that the second equality holds in the residue field. Through degree $p-1$, reduction modulo $p$ in $1+\sum_{a\in H_p}(1+X)^a$ depends only on the residues of the positive representatives $a$. It gives the polynomial $X^{p-1}$ in these degrees. Consequently

$$
               v(\beta)=1/p,\qquad \beta^p/p\equiv-1
               \quad\text{in the residue field}.
 \tag{9}
$$

Let $\Delta$ be the difference of the automorphism indexed by $1-p$ and the identity on $K_p$, using the same automorphism on its containing cyclotomic field. We claim

$$
                    v(\Delta^j\beta)=(j+1)/p
                       \qquad(0\le j<p).
 \tag{10}
$$

To verify this, give each power of $t$ weight one per degree and each factor $p$ in an integer coefficient weight $d$. In this convention

$$
 \Delta t=-(1+t)\frac{(1+t)^p-1}{(1+t)^p}
$$

has unique lowest term $-t^p$. On a positive power $t^l$ the difference gains at least $p-1$ in weight, with leading term $-l t^{l+p-1}$ when $p\nmid l$. Constants disappear. These estimates hold term by term in convergent series with integer coefficients, by substituting $(1+t)^{1-p}-1$ for $t$. The unique lowest term of $\beta$ is $t^{p-1}$ modulo higher weight. In the first $p-1$ applications the input leading exponents are $(j+1)(p-1)$ for $0\le j\le p-2$, all prime to $p$. Hence the successive lowest terms remain unique with unit coefficients, proving (10).

Let $\mathbb Z_{(p)}$ denote the rationals whose denominators are prime to $p$. For rational numbers $u_j$ put $w=\sum_j u_j\beta_{p,j}$. Formula (10) gives the following three exact tests.

* $v(w)\ge1/p$ if and only if every $u_j\in\mathbb Z_{(p)}$.
* $v(w)>1/p$ if and only if this integrality holds and $\sum_j u_j\equiv0\pmod p$.
* $v(w)>1$ if and only if every $u_j\in p\mathbb Z_{(p)}$.

Indeed changing from the translates to the iterated differences is triangular over the integers with diagonal one, by the binomial theorem. In the difference basis the degree-zero coefficient is $\sum_j u_j$. The nonzero terms have distinct fractional parts of valuation, so their minimum cannot cancel. In the last test even the basis vector of valuation exactly one must have coefficient divisible by $p$.

### All places over the same prime

For a tuple $z$ on the digits other than $p$, let $B'_z$ denote the product of their periods. For a fixed $z$, the list $(c_{j,z})_j$ in (8) is called a $p$-line. Orthogonality on the other digits gives

$$
       \sum_j c_{j,z}\beta_{p,j}
              =\frac{\operatorname{Tr}_{K/K_p}(y B'_z)}{e_p^2}.
 \tag{11}
$$

For any of the three valuation inequalities above, if it holds for $y$ at **all** places over $p$, it holds on the left of (11). Every conjugate in the trace has the required bound, $B'_z$ is integral and $e_p$ is a unit there. Conversely, if the bound holds for all these lists, reconstruction by multiplication by the $B'_z$ and addition preserves it. The list valuations just proved are independent of the embedding.

If $y$ is an algebraic integer, then $c_x=\operatorname{Tr}(yB_x)/N^2$ is integral away from the support. Indeed a finite family of algebraic integers generates a ring finite as a module over the integers, by reducing powers with their monic equations. Every element of that ring is integral by the characteristic polynomial of multiplication on this free module. This applies to the conjugates in the trace, and the resulting rational algebraic integer is an integer by the rational root test. Thus requiring $v(y)\ge1/p$ at all the indicated places for every $p\mid N$ makes every coefficient $c_x$ an integer. Conversely such an array gives an algebraic integer with those bounds.

## 4. The line test and the minimum

Condition (1) forces $v(y)=1/p$, since otherwise the two terms would have distinct valuations with minimum at most one. Divide by $\beta^p$ in (1) and use (9) to get

$$
              (y/\beta)^p\equiv e_p
              \quad\text{in the residue field}.
$$

The $p$th-power map is injective there and fixes the prime field. Equivalently $v(y-e_p\beta)>1/p$. The coefficient array of $e_p\beta$ has one in position zero on each $p$-line and zero elsewhere because $\sum_z B'_z=e_p$. By (11) and the first two local tests, condition (1) on algebraic integers is exactly

$$
      c_x\in\mathbb Z,\qquad
      \sum_{j=0}^{p-1}c_{j,z}\equiv1\pmod p
         \quad\text{on every }p\text{-line}.
 \tag{12}
$$

Subtracting $a^p(y^p+N)$ from the expression in (2) leaves $N(a^N-a^p)$. Under (1), the extra requirement is therefore $a^N\equiv a^p\pmod p$ for all integers $a$, equivalent to $p-1\mid N-1$ by cyclicity of $\mathbb F_p^\times$.

### An array estimate

We give the argument for general prescribed line residues, since more precise local conditions will change them. Let $V$ be a squarefree product of primes, and let an integer array $c$ on the product of these digit sets have all its $q$-line sums congruent to $r_q$ modulo $q$, where $0\le r_q<q$. Put $T_c=\sum_x c_x$ and $s'=\sum_{q\mid V}r_q/q$, with sums over primes.

Summing the $V/q$ lines gives $T_c\equiv(V/q)r_q\pmod q$. Hence

$$
                    T_c\in V s'+V\mathbb Z .
 \tag{13}
$$

Fix a digit $q$ and average the array over all other digits, obtaining a list $a_j$. The differences $a_j-a_l$ are integers. Indeed, for every prime $p\mid V/q$ each numerator of $a_j$ is a sum of $V/(pq)$ lines in direction $p$ with the same prescribed residue. Thus all numerator differences are divisible by $V/q$. Write $a_j=a_0+n_j$ with integral $n_j$. Then

$$
          \sum_j n_j=T_c/(V/q)-q a_0\equiv r_q\pmod q,
$$

where the denominators on the left are prime to $q$. Subtracting a common integer from all the $n_j$ and adding it to the offset, we may take $\sum n_j=r_q$. By $n_j^2\ge n_j$ for integers the variance of this list, with uniform weights, is at least $r_q(q-r_q)/q^2$, with equality precisely for $r_q$ ones and the rest zero in the adjusted integer list.

The centered conditional averages are the orthogonal projections of the centered array onto the spaces of mean-zero single-digit functions. These spaces are mutually orthogonal by uniform counting. Consequently

$$
       \frac1V\sum_x c_x^2\ge (T_c/V)^2+
                  \sum_{q\mid V}\frac{r_q(q-r_q)}{q^2}.
 \tag{14}
$$

Equality forces the absence of any residual component and equality in each variance estimate. The exact arrays attaining equality at the total $V(s'-l)$ are

$$
             c_x=\sum_{q\mid V}[x_q\in J_q]-l,
      \qquad |J_q|=r_q,\quad l\in\mathbb Z .
 \tag{15}
$$

Indeed these have the prescribed sums on lines because terms from other digits are constant along a line, and their totals agree with (13). This also covers $V=1$ with one array position and no lines.

For (12) take $V=N$ and all $r_p=1$. Equations (13) and (14) give the trace progression and (3). At $T=D-lN$ the minimizers are explicitly

$$
            y=\sum_p e_p\beta_{p,j_p}-lN .
 \tag{16}
$$

This follows by summing $B_x$ over the indicated single-digit slices and using $\sum_x B_x=N$. Independent digit rotations give exactly one Galois orbit. This proves Theorem 1. $\square$

## 5. The power sum and the separate relative traces

Assume $p-1\mid N-1$ for every $p\in S$. Consider the single element

$$
                     U=\sum_{a=0}^{N-1}\xi^{a^N}.
$$

**Proposition 3.** The element $U$ is one of the basis vectors $B_x$. It has trace $N$ and $\mathcal E(U)=1/N$. Its relative trace to each $K_p$ passes the test at $p$, but $U$ itself fails (1) at some place over each $p$.

**Proof.** For each $p$ choose $d_p$ inverse to $e_p^2$ modulo $p^2$. Then $\sum_p d_p e_p^2\equiv1\pmod{N^2}$ by reduction modulo every $p^2$. It follows that

$$
              \xi^{a^N}=\prod_p\zeta_{p^2}^{d_p a^N}.
$$

Since $p\mid N$, the binomial theorem shows that $a^N\bmod p^2$ depends only on $a\bmod p$. The zero residue gives zero. For nonzero residues, $a^{N(p-1)}\equiv1\pmod{p^2}$ because $a^{p-1}\equiv1\pmod p$ and $p\mid N$. Also $a^N\equiv a\pmod p$ by the shift. The nonzero values therefore run once over $H_p$. Multiplication by $d_p$ makes this one coset of $H_p$. Factoring the sum over the independent digits now gives $U=B_x$ for the tuple of coset indices $x$. Its trace and energy follow from (7).

For each $p$, the relative trace of $U$ to $K_p$ is $e_p\beta_{p,x_p}$. The second test following (10) shows that this differs from $e_p\beta_{p,0}$ by an element of valuation strictly greater than $1/p$. On the other hand $U$ has just one nonzero entry in its array, of value one. In every direction there are $e_p>1$ lines, so some line misses that entry. Equation (12) at that prime proves the failure. $\square$

If the congruences $e_p\equiv1\pmod p$ also hold, the sum of the relative traces minus $mN$ is exactly the minimizer (16) of trace $N$ for these digits. Passing from $U$ to this element increases the energy by

$$
                          m-s_2+1/N^2>m-1/4.
$$

The small value $1/N$ is the cost of $U$. Correct first coefficients for its relative traces do not ensure the simultaneous condition on $U$ itself.

**Example.** Let $N=561=3\cdot11\cdot17$. The three predecessors divide 560, and the cofactors are $187,51,33$ with respective residues $1,7,16$ at their own primes. Here $D=271$. Under (2) the nearest admissible value of $T$ to zero is 271, so the unconstrained minimum is $333/561$. Indeed the array at $l=0$ has sum of squares

$$
         D+2(3+11+17)=333
$$

by counting the single-digit indicators and their pairwise intersections. The element $U$ has trace 561 and energy $1/561$, whereas trace 561 would require $T=1$, outside the admissible progression.

## 6. A stronger condition at selected primes

Now assume both arithmetic congruences

$$
             e_p\equiv1\pmod p,\qquad p-1\mid N-1
             \qquad(p\in S).
 \tag{17}
$$

In particular $m=(D-1)/N$ is a positive integer. Put

$$
                 h_p=\frac{N-1}{p-1}
                    =1+p^2\frac{e_p-1}{p(p-1)}.
$$

Since $p\equiv1\pmod{p-1}$, the shifts give $p-1\mid e_p-1$, so the last quotient is integral. At a selected prime we use the local value

$$
        J_p=1+h_p\sum_{a=1}^{p-1}\zeta_{p^2}^{a^N}
            =1+h_p(\beta_{p,0}-1).
$$

The equality follows from the same local power calculation as in Proposition 3. In particular $J_p-\beta_{p,0}$ is divisible by $p^2$. Also $v((e_p-1)\beta_{p,0})\ge1+1/p$. Hence

$$
                   v(J_p-e_p\beta_{p,0})>1
                   \qquad(v\mid p).
 \tag{18}
$$

For a subset $R\subseteq S$ retain (2) everywhere and impose

$$
           v(y-J_p)>1\qquad(p\in R,\ v\mid p).
 \tag{19}
$$

The strict inequality is material. The trace-$N$ minimizer (16) with all $j_p=0$ already satisfies $v(y-J_p)\ge1$ at every place over every support prime. This follows from (18) because $mN$ and each $e_q$ with $q\ne p$ are divisible by $p$.

**Theorem 4.** Put $U_R=\prod_{p\in R}p$ and $V=N/U_R$. For every prime $q\mid V$, let $r_q$ be the representative of $U_R^{-1}\bmod q$ in $\{1,\ldots,q-1\}$. Define

$$
 s'=\sum_{q\mid V}\frac{r_q}{q},\qquad
 W=\sum_{q\mid V}\frac{r_q(q-r_q)}{q^2}.
$$

For a tuple $x$ on the selected digits put

$$
                 K_R(x)=\sum_{p\in R}e_p[x_p=0].
$$

Without prescribing the global trace, the exact minimum of $\mathcal E(y)$ under (2) and (19) is

$$
 U_R^2 W+\frac1{U_R}\sum_x
     \operatorname{dist}\big(K_R(x)+U_Rs',U_R\mathbb Z\big)^2 .
 \tag{20}
$$

Here the sum is over all $U_R$ selected tuples, and distance is ordinary distance on the real line.

**Proof.** By (18), (11) and the third test following (10), condition (19) says exactly that the coefficient array of $y$ reduces modulo $p$ to the array of $e_p\beta_{p,0}$ for each selected $p$. In other words,

$$
                         c_{x,z}\equiv[x_p=0]\pmod p
                         \qquad(p\in R),
$$

where $z$ denotes the unselected digits. The conditions in the selected directions in (12) now hold automatically. The Chinese remainder theorem and (17) give

$$
                     c_{x,z}=K_R(x)+U_R a_x(z)
 \tag{21}
$$

for integer arrays $a_x$. Indeed $e_p\equiv1\pmod p$ and all other cofactors vanish there.

For $q\mid V$ a $q$-line sum of $a_x$ must be congruent to $r_q$ modulo $q$. The constant term $K_R(x)$ is counted $q$ times and the scaling factor is $U_R$. Conversely these line conditions suffice. In particular the total of $a_x$ at fixed $x$ is congruent to $(V/q)r_q$ modulo $q$, since there are $V/q$ lines. The factor $r_q$ is necessary even under (17).

For each $x$ separately, (13) shows that the mean of (21) ranges in $K_R(x)+U_Rs'+U_R\mathbb Z$. The variance is at least $U_R^2W$ by (14). For any chosen mean, (15) attains the variance bound. Taking the closest mean to zero independently at each $x$ is allowed since the selected congruences already hold pointwise. Averaging the resulting mean squares over $x$ proves (20). $\square$

For $R=\varnothing$, the minimum in (20) reduces to (5) because $s=m+1/N$ and the nearest integer to $s$ is $m$. At $R=S$ the sum over unselected primes is empty and the minimum comes from choosing the representative of each $K_R(x)$ of least absolute value modulo $N$. Thus both ends of the range have direct array descriptions.

## 7. The cost at one prime

**Corollary 5.** For $R=\{p\}$ write $a=(e_p-1)/p$ and $b=a(1-1/e_p)$. With $W$ as in Theorem 4, the minimum is

$$
 p^2 W+
 \frac{(p-1)\operatorname{dist}(b,p\mathbb Z)^2+
             \operatorname{dist}(b+1,p\mathbb Z)^2}{p}.
 \tag{22}
$$

It is strictly greater than $m$. When $p=\min S$ the first term alone satisfies

$$
                    p^2W\ge\frac{(k-1)(p-1)}2 .
 \tag{23}
$$

**Proof.** Write $p r_q=1+j_q q$ at every other prime. Then

$$
 p s'=\sum_{q\ne p}\frac1q+\sum_{q\ne p}j_q
     =C-\frac a{e_p},
 \qquad C=m+\sum_{q\ne p}j_q.
$$

Since $e_p p s'$ is an integer multiple of $p$, we have $C e_p\equiv a\pmod p$. Thus $C\equiv a\pmod p$ by (17). It follows that $p s'$ differs from $b$ by a multiple of $p$. The term $K_R(x)$ is one modulo $p$ for the one digit $x_p=0$ and zero otherwise. This gives (22).

For each $q\ne p$, the minimum of $r_q(q-r_q)$ on the permitted residues is $q-1$. Hence

$$
 p^2 W\ge p^2\sum_{q\ne p}\frac{q-1}{q^2}
       >p^2(m-1/4-1/p)>m .
$$

For the last inequality use $m\ge1$ and $p\ge3$, which give $m-1/4-1/p\ge5m/12$. If $p$ is the least prime, then $q>p$ and $1\le j_q\le p-1$. Both numbers

$$
     \frac{r_q}{q}=\frac{j_q+1/q}{p},\qquad
     1-\frac{r_q}{q}=\frac{p-j_q-1/q}{p}
$$

are at least $(1-1/q)/p$, and the larger is at least $1/2$. Their product times $p^2$ is at least $p(1-1/q)/2>(p-1)/2$. Summing proves (23). $\square$

## 8. Scope of the comparison

Under (17), the trace-$N$ problem with the first local tests has minimum strictly below $m$. Strengthening even one prime as in (19) puts the minimum strictly above $m$, even if the trace is allowed to vary. These two conclusions refer to different precision requirements on a common field. There is no reason in the argument that a minimizer for the first requirement must pass the second.

In particular, a construction satisfying (2) at trace $N$ with energy at most $3/4$ would contradict (5) for every positive index. Proposition 3 explains why the natural low-energy power sum fails that requirement. The argument supplies no such construction and leaves the Agoh–Giuga conjecture open.

---

Prepared with substantial AI assistance in the mathematics, writing, and internal checks. This preprint has not undergone independent human peer review. The [formal index](../lean/README.md) describes the scope of the Lean proofs.
