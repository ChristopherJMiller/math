# Denominators of rational cyclic Gram matrices with long orthonormal windows

**Muad’Dib** · 28 December 2026 · Preprint v1


**Abstract.** Consider a rational cyclic Gram matrix of $N$ unit vectors in which every $h$ consecutive vectors are orthonormal. How small can the common denominator of their pairings be if the rank is less than $N$? For odd squarefree $N$, write $w=N-2h$. If $0<w<N/2$ and a clearing denominator $b$ satisfies $bw\tan(\pi w/N)<1$, then $b$ is even. A double zero of an integral Laurent polynomial gives divisibility by a prime square at neighboring orders of roots of unity. Given an odd squarefree composite satisfying the Agoh–Giuga conditions with at least 8,146 factors, we construct rational examples of rank $N-\varphi(rst)$ with $h>N/2-N^{0.335}$, where $r<s<t$ are the three smallest prime factors. Every even $b\ge128t^{12}$ occurs as the exact denominator. For fixed $r,s,t$ and $w$ of order $N^{1/3}$, the construction of odd denominators matches the lower bound in its exponent of $N$. Finally, under the shift divisibilities and a spectral normalization, we give a full-rank criterion using integral squared lengths of subgroup sums when the denominator is coprime to $N$. The existence of such an arithmetic support remains open.

## 1. The problem and main results

Let $N$ be an odd squarefree composite with prime factors $S$, and put $k=|S|$ and $e_p=N/p$. A rational cyclic Gram matrix has entries $f_{j-i}$ on $\mathbb Z/N$, where $f_j\in\mathbb Q$, $f_{-j}=f_j$, $f_0=1$, and the matrix is positive semidefinite. For a positive integer $h$, an **orthonormal window** of length $h$ means

$$
 f_j=0\qquad (0<|j|<h).
$$

Here the indices in the inequality are integers read modulo $N$. The **exact denominator** is the least positive integer $b$ for which $bf_j$ is integral for every $j$. A clearing denominator may be any positive multiple of it. Define

$$
 F(z)=\sum_{j=0}^{N-1}f_j z^j,\qquad w=N-2h.
$$

The eigenvalues are $F(z)$ on the $N$th roots of unity. We call an order $d\mid N$ **missing** if $F$ vanishes at a primitive $d$th root. Rationality makes this independent of the choice of primitive root by irreducibility of the cyclotomic polynomial $\Phi_d$. Several results assume the normalization

$$
 F(z)=1\quad\text{if the order of }z\text{ is }1\text{ or a prime dividing }N. \tag{1}
$$

The arithmetic application uses the two conditions

$$
 \sum_{p\in S}e_p=mN+1,\qquad p-1\mid N-1\quad(p\in S), \tag{2}
$$

where $m$ is a positive integer. We call the divisibilities on the right the shifts. The power sum $\sum_{x=0}^{N-1}x^{N-1}$ is $-1$ modulo $N$ exactly under (2) in this squarefree composite setting. Indeed, modulo $p$ every digit occurs $e_p$ times. Summing over the nonzero residues gives $-e_p$ when the shift holds, and zero otherwise. The conditions $e_p\equiv1\pmod p$ for all $p$ are equivalent to the first equality in (2) for some integer $m$, by reduction at each prime. Positivity follows since the sum exceeds one.

For our explicit size estimates we **assume** $k\ge8146$ in addition to (2). We give all inequalities needed in this range and make no use of a lower-bound theorem for $k$. Write $r<s<t$ for the first three factors, $P$ for the largest, and $d=rst$. Elsewhere $d$ can denote any specified divisor of $N$.

**Theorem 1 (prescribed denominators).** Under (2) and $k\ge8146$, there is a rational cyclic Gram matrix of exact denominator $b$ for every integer $b$ satisfying either of the bounds

$$
 \begin{aligned}
 &b\text{ even},\quad b\ge128t^{12},\\
 &b\text{ odd},\quad b\ge2^{26}t^7\left\lceil(N/d)^{1/3}\right\rceil .
 \end{aligned} \tag{3}
$$

The examples have normalization (1), rank $N-\varphi(d)$, and

$$
 h>N/2-N^{0.335},\qquad |f_h|=1/b .
$$

They realize the vertex data in Section 2 in their orbit span. The shift by one has order $N$. Each window together with all vertices generates a positive integral lattice in its rational span. The lattice may depend on the window. The first excluded lag already has the full denominator.

**Theorem 2 (double contact).** Let $N$ be odd and squarefree. For a rational cyclic Gram of rank below $N$ with $0<w<N/2$, suppose

$$
 bw\tan(\pi w/N)<1 \tag{4}
$$

for a clearing denominator $b$. Then $b$ is even. For each missing order $d$, each prime $p\mid d$ and every $\eta$ of order $d/p$,

$$
 bF(\eta)\in p^2\mathbb Z[\eta]. \tag{5}
$$

With (1), take $d$ minimal under divisibility among missing orders. Then $p^2<2b$ for every $p\mid d$. A missing order $d=pq$ with distinct primes $p,q$ forces $2d^2\mid b$. If $d=pq\ell$ has three prime factors and $p^2>b$, then $q\ell\mid p^2-b$ and neither $q^2$ nor $\ell^2$ exceeds $b$.

**Theorem 3 (subgroup sums).** Let $b$ clear the rational cyclic Gram matrix. Assume (1), all shifts, $\gcd(b,N)=1$ and

$$
 0<w<N/3,\qquad \sec(\pi w/N)-1<1/N,\qquad
 Y=\frac{2w}{1-2w/N}.
$$

For any unit orbit $u_j$ with this Gram, rank $N$ follows if

$$
 \left\|\sum_{j=0}^{N/e-1} u_{ej}\right\|^2\in\mathbb Z \tag{6}
$$

for every composite divisor $e\mid N$ with $e\le Y/(Pr)$. Here $P,r$ are the largest and smallest prime factors of $N$, respectively. Under (2), $k\ge8146$ and $0<w<2N^{0.335}$, the cutoff can be reduced to $Y/(Pt)$. A rule using only selected divisors is given in Section 7.

The proofs use finite Fourier diagonalization, an elementary trigonometric estimate proved below, and basic cyclotomic facts. To recall the latter, let $g$ be the monic minimal polynomial of a primitive $d$th root over $\mathbb Q$. By Gauss's lemma it divides $X^d-1$ over $\mathbb Z$. If raising the root to a prime $l\nmid d$ took it to a root of a different irreducible factor $g_1$, then $g(X)$ would divide $g_1(X^l)$. Modulo $l$ this forces a common factor of $g$ and $g_1$, contradicting separability of $X^d-1$. Iterating over prime factors of exponents coprime to $d$ yields all primitive roots, so $g=\Phi_d$ and its degree is $\varphi(d)$. The constructions distinguish integrality on a window from integrality at selected primes on the whole orbit. They will also show how subgroup lengths can detect a rank defect even when those local tests pass.

## 2. Rational realization and the vertex constraint

For a symmetric list $f$, the vectors with entries $z^j$, $z^N=1$, diagonalize the matrix $(f_{j-i})$. They are mutually orthogonal by the finite geometric sum. Thus positivity is equivalent to $F(z)\ge0$ at those roots, and the number of positive values is the rank. A rational positive realization is obtained by equipping $\mathbb Q^N$ with this Gram and passing to the quotient by the kernel. The standard generators descend to unit vectors $u_j$. Translation of the generators preserves the form and kernel. Its order is $N$ if every prime order survives, since the least common multiple of these primes is $N$.

We also allow the signed conditions $e_p\equiv\sigma_p\pmod p$ with $\sigma_p\in\{1,-1\}$. Put

$$
 m_0=\sum_p\sigma_p/p-1/N,\qquad
 X_{jx}=\sum_p\sigma_p[j\equiv x\pmod p]-m_0 .
$$

Brackets denote indicators. The integer $Nm_0$ reduces to zero at each prime, so $m_0$ is integral. Under (2) all signs are positive and $m_0=m$. The matrix $X$ has row and column sums one. Its eigenvalue on constants is one, its eigenvalues at order $p$ are $\sigma_p e_p$, and all remaining eigenvalues are zero. Indeed summing a character over a digit fiber kills it unless its order divides the digit prime.

The required vertices $v_x$ have pairings

$$
 (u_j,v_x)=X_{jx},\qquad (v_x,v_y)=(X^\top X)_{xy}. \tag{7}
$$

Under (1), the orbit Gram acts identically on the columns of $X$. Thus $v_x=\sum_j X_{jx}u_j$ realizes (7), including simultaneous translation. Half the squared distance of two vertices is

$$
 \sum_{p\in S} e_p[x\not\equiv y\pmod p].
$$

To check this, subtract the two columns. The distinct digit differences have mean zero and are orthogonal by the Chinese remainder theorem. Each changed digit contributes squared norm $2e_p$. Under (2) the half squared distance reduces to $(x-y)^{N-1}$ modulo $N$. Each orthonormal window and all vertices have integral mutual pairings. Their integer span is discrete in its rational span, since a finite list of rational vectors has a common coordinate denominator in any rational basis.

Conversely, for any joint realization of (7) let $x_z$ denote the eigenvalue of $X$ at $z$. The Gram of the combined list has frequency blocks

$$
 \begin{pmatrix} F(z)&x_z\\x_z&x_z^2\end{pmatrix}.
$$

At $x_z\ne0$ positivity requires $F(z)\ge1$ and the second vector adds one rank precisely for strict inequality. At $x_z=0$ the ranks are unchanged. By conjugacy, equality to one propagates within each primitive order. Thus, with $J$ the set of orders among $\{1\}\cup S$ at which $F$ exceeds one, the extra dimension in the joint span is exactly

$$
 \operatorname{rank}_{\mathrm{joint}}-\operatorname{rank}_{\mathrm{orbit}}
 =\sum_{p\in J}\varphi(p),\qquad \varphi(1)=1. \tag{8}
$$

In particular, under (7), condition (1) is equivalent to containment of all the vertices in the orbit span.

## 3. A first construction and the cost of changing low frequencies

For this section let $d$ be any composite divisor of $N$. Set

$$
 \ell_p=\frac d{\gcd(d,p)},\qquad B=\sum_p(\ell_p-1)p,\qquad
 a=(N-d)/2,\qquad h=a-B.
$$

Assume $h>0$. The Laurent radius of a polynomial is the largest absolute exponent with nonzero coefficient. On $|z|=1$ write

$$
 A_p(z)=\ell_p^{-1}\sum_{j=0}^{\ell_p-1}z^{pj},\qquad
 H(z)=\prod_p(1-|A_p(z)|^2),\qquad
 F(z)=1-\Re(z^a)H(z).
$$

We interpret $|A_p|^2$ as $A_p(z)A_p(z^{-1})$, and real parts by half the sum with the reversed Laurent polynomial. Coefficients of $F$ are read modulo $z^N-1$.

Each factor of $H$ lies between zero and one. At order $p$ the corresponding $A_p$ equals one. At any composite order dividing $d$, every $z^p$ is nontrivial of order dividing $\ell_p$, so all $A_p$ vanish. As $\gcd(a,N)=d$, the only zeros of $F$ on the grid of $N$th roots occur at the composite orders dividing $d$, and all those orders are missing. The rank is

$$
 N-d+1+\sum_{p\mid d}(p-1),
$$

by counting the $d$th roots of order one or prime. The intervals of exponents in the two translated copies of $H$ are $[h,a+B]$ and $[h+d,N-h]$. Only the earlier copy reaches $h$. The outermost coefficient of each factor of $H$ is $-1/\ell_p^2$. Since $\prod_p\ell_p=d^{k-1}$, the coefficient

$$
 f_h=\frac{(-1)^{k+1}}{2d^{2(k-1)}}
$$

certifies the exact denominator, which clears all the other coefficients too. The constant coefficient is one. In particular, if $d$ is a product of two primes, the rank deficiency is $\varphi(d)$.

There is flexibility even at this fixed run length. Given any subset $J\subseteq\{1\}\cup S$, we can attain the extra rank (8) with this same orbit rank and first failed lag. For a selected prime $p$, use $s=p$ if $p\mid d$, and otherwise let $s$ be the least prime dividing $d$. Define

$$
 G_p=|A_s|^2\prod_{i\in S\setminus\{p\}}\frac{|1-z^i|^2}{4}.
$$

For order one use the least prime $s\mid d$ and put

$$
 G_1=|A_s|^2\prod_{i\in S}
 \left|\frac{1+z+\cdots+z^{i-1}}{i}\right|^2.
$$

These functions lie in $[0,1-H]$ since $H\le1-|A_s|^2$. Each is positive at its designated order and zero at all other orders of $\{1\}\cup S$. For $p\nmid d$ this uses $p\nmid s\ell_s$. Choose positive rationals $\epsilon_p$ of sum less than one over $J$ and replace $F$ by

$$
 F'=F+\sum_{p\in J}\epsilon_p\Re(z^{(N-p)/2})G_p .
$$

At the designated order the corresponding cosine equals one. Where $H<1$ the combined perturbation has modulus less than $1-H$, and where $H=1$ it vanishes. This preserves exactly the missing frequencies.

The Laurent radius of $G_p$ is at most $(\ell_s-1)s+\sum_{i\ne p}i$. For $s=p$ this is less than $B$, since all $\ell_i\ge3$ and $p<d$. For $s\ne p$ the saving from $B$ is at least $(d-1)p-s>(p-d)/2$, using $s\le d/3$. For $G_1$ the saving is at least $\sum_{i\ne s}i-(s-1)>0$ since another prime of $d$ exceeds $s$. Thus all perturbations are strictly inside the initial lag interval $[h,N-h]$. The joint blocks from Section 2 are positive semidefinite and yield a rational realization by quotienting the combined Gram by its kernel. This proves the simultaneous assertion about (8). It does not assert the old denominator for the perturbed coefficients.

For a numerical illustration take $N=595455=3\cdot5\cdot7\cdot53\cdot107$. The signs are $(-1,1,1,-1,1)$ and $m_0=0$. With $d=15$ this gives $h=295360$, rank $N-8$ and exact denominator $5125781250$. Choosing $J=\{1,3,5\}$ increases the joint rank to $N-1$ while leaving the orbit rank unchanged. This example fails (2).

## 4. A bound on the samples and the double-contact theorem

We prove Theorem 2. Set

$$
 H_b(z)=b+\sum_{j=h}^{N-h}bf_jz^{2j-N},\qquad
 A(x)=H_b(e^{ix})/b-1,\qquad M=\max_x|A(x)|.
$$

All the exponents of $A$ are odd, so $A(x+\pi)=-A(x)$. Symmetry makes $A$ real of trigonometric degree at most $w$. At the samples $x=2\pi l/N$ we have $1+A(x)=F(e^{2ix})\ge0$. Squaring permutes the $N$th roots, so the rank defect gives $M\ge1$.

We need the [Bernstein–Szegő inequality](https://publicatio.bibl.u-szeged.hu/3240/1/2150364.pdf#page=4) for real trigonometric polynomials. In the notation above it gives

$$
 |A'(x)|\le w\sqrt{M^2-A(x)^2}.
$$

For a proof, put $C=A/(M+\epsilon)$ with $\epsilon>0$. Suppose at some point the derivative magnitude exceeds $w\sqrt{1-C(x)^2}$. Compare $C$ with a translate of $\cos(wx)$ having the same value and derivative sign there. At the $2w$ alternating extrema of the cosine, the difference has strict alternating signs. The crossing at the chosen point has the wrong direction for its bracketing extrema, so that interval contains two further crossings. This exceeds the maximum of $2w$ zeros of a nonzero trigonometric polynomial of degree $w$, obtained by multiplying by $e^{iwx}$ and using the polynomial root bound. This proves the inequality for $C$ with bound one. Integrating the derivative of $\arcsin C$ and letting $\epsilon$ decrease to zero also shows that $\arcsin(A/M)$ is $w$-Lipschitz.

At a point attaining $-M$ there is a sample within $\pi/N$. The sample is at least $-1$, hence for $w<N/2$,

$$
 \arcsin(1/M)\ge\pi/2-\pi w/N,\qquad M\le\sec(\pi w/N). \tag{9}
$$

At a primitive root $\xi$ of any missing order $d$, $H_b(\xi)=0$. The algebraic integer $\xi H_b'(\xi)$ has magnitude

$$
 b|A'(\arg\xi)|\le bw\tan(\pi w/N)<1 .
$$

All conjugates obey the same strict bound. The algebraic norm is an integer of absolute value below one, so this derivative vanishes. Clearing Laurent powers and dividing by monic polynomials yields $\Phi_d^2\mid H_b$ in $\mathbb Z[z,z^{-1}]$. Here $\Phi_d$ is the cyclotomic polynomial. Moreover $z H_b'\equiv H_b-b\pmod2$ because all nonconstant exponents are odd. Evaluating at a double root puts $b/2$ in $\mathbb Z[\xi]$, proving evenness. These steps do not require normalization (1).

For a prime $p\mid d$ set $s=d/p$. Squarefreeness gives

$$
 \Phi_s(z^p)=\Phi_s(z)\Phi_d(z),\qquad
 \Phi_d(z)\equiv\Phi_s(z)^{p-1}\pmod p.
$$

At a primitive $s$th root the factor $\Phi_d$ is therefore divisible by $p$ in the ring of cyclotomic integers. The double factor and $H_b(z)=bF(z^2)$ on the grid prove (5), since squaring permutes the primitive $s$th roots. The same reduction works with a single factor. If $bF$ takes the integer value $C$ at order $s$, then at order $s/l$ it is congruent to $C$ modulo the prime $l\mid s$. Apply the same reduction to $bF-C$.

Take $d$ minimal under divisibility and $\eta$ of order $s$. The algebraic integer $x=bF(\eta)/p^2$ is nonzero. Every conjugate is positive and has size at most

$$
 \frac{b(1+\sec(\pi w/N))}{p^2}<\frac{2b+1}{p^2},
$$

since $\sec u-1<\tan u$ for $0<u<\pi/2$ and $w\ge1$. If $p^2\ge2b+1$, its nonzero norm has absolute value below one. Thus $p^2<2b$ since $p$ is odd. If $p^2>b$, every conjugate lies in $(0,2)$, so the same norm argument on $x-1$ forces $x=1$.

For $d=pq$, (1) and (5) imply $p^2q^2\mid b$. Evenness gives the asserted factor two. For $d=pq\ell$ and $p^2>b$, the constant value $p^2$ of $bF$ at order $q\ell$ descends modulo $q$ and $\ell$, giving $q\ell\mid p^2-b$. If also $q^2>b$, then $pq\mid p^2+q^2-b$. Yet $\sqrt b<p,q<\sqrt{2b}$ gives

$$
 pq<p^2+q^2-b<2pq
$$

by $pq>b$ and $(p-q)^2<b$. This proves Theorem 2.

### A denominator bound without the contact hypothesis

Let the rank be below $N$ and assume only $F(1)>0$ in place of (1), retaining the cyclic Gram and window assumptions. With $r$ the least prime divisor of $N$, we have

$$
 b^2\ge\frac{(r-1)h}{N-h}.
$$

Indeed at a missing order $d$, collect the rational relation $F(\zeta_d)=0$ by exponents modulo $d$. Its grouped coefficients cannot all vanish since their sum is $F(1)$. At least $r$ of them must be nonzero. Otherwise split the exponents into their CRT coordinates modulo $p$ and $d/p$ for a prime $p\mid d$. The relation becomes a sum of powers of a primitive $p$th root with coefficients in $\mathbb Q(\zeta_{d/p})$. That root has degree $p-1$ over this field by the cyclotomic degree formula, so all $p$ coefficients are equal. At least one group is empty, hence each group sums to zero. Any nonempty group now gives a shorter-conductor relation with distinct remaining exponents and fewer than $r$ terms. This contradicts induction, starting with the impossibility of a nonzero single coefficient at order one.

There are therefore at least $r-1$ nonzero off-diagonal correlations of magnitude at least $1/b$. Applying Bessel's inequality to $u_0$ on each of the $N$ windows gives $h\sum_j f_j^2\le N$. The bound follows from $f_0=1$.

### Two boundary examples

At $N=105$, prescribe eigenvalue zero at order 15, $5/3$ at order 21 and one elsewhere. The inverse transform is

$$
 f_j=[j=0]+\frac{r_3(j)}{105}\left(-r_5(j)+\frac23r_7(j)\right),
 \qquad r_p(j)=p[p\mid j]-1 .
$$

Indeed $r_p$ is the sum of the nontrivial order-$p$ characters. Here $f_0=1$, $f_1=-1/315$ and 315 clears every coefficient. The odd denominator and missing pair are possible because $h=1$ is outside the width range. Conversely at $N=105$, take $f_0=1$, $f_{52}=f_{53}=-1/2$ and all other coefficients zero. Now $w=1$, $b=2$ and (4) holds. The polynomial $H_b=2-z-z^{-1}$ has a double root at one. The only missing order is one, excluded by (1).

## 5. The even denominator construction

We return to (2), $k\ge8146$, $r<s<t$ the three smallest factors and $d=rst$. We first construct a family of filters that will be used for both parities of $b$.

### Grouping the prime factors

For every $p\mid N$, $e_p-1$ is positive and divisible by $p$ and by $p-1$. Hence $p^3<2N$. Also $t\le N^{1/(k-2)}$ and $t<3k$, the latter since the total reciprocal sum exceeds one and $1/r+1/s\le8/15$.

Group the primes outside $d$ starting with singletons. Merge any two groups whose combined product is at most $2N^{1/3}$ until no merger remains. Six surviving groups would give three disjoint pairs of groups with combined product exceeding $8N$. Thus at most five survive. Pad with empty groups until there are at least three, then place $r,s,t$ into distinct groups. The final group products $L_i$, $1\le i\le g$, satisfy $3\le g\le5$ and $L_i\le2tN^{1/3}$. At each group select two different primes among $r,s,t$ absent from that group as available choices.

A choice vector $v$ selects one available prime $p_i$ per group. Define

$$
 \begin{aligned}
 J_{i,p}(z)&=1-\frac1{p^2}
 \left|\sum_{j=0}^{p-1}z^{jL_i d/p}\right|^2,\\
 H_v(z)&=\prod_i J_{i,p_i}(z),\qquad c_v=\prod_i p_i^2 .
 \end{aligned}
$$

On the unit circle $0\le H_v\le1$. Every $H_v$ vanishes at 1 and at every support prime order, by the group containing that prime. At a primitive $d$th root the geometric sums vanish because $p_i\nmid L_i$, giving $H_v=1$. At each proper divisor order of $d$ at least one $H_v$ is zero. Indeed a prime missing from that order can be selected in a group containing a different prime of $d$.

The Laurent polynomials $c_vH_v$ have integer coefficients. Let $\ast$ denote the vector choosing the larger available prime in every group. The largest radius

$$
 B=\sum_i L_i d(1-1/p_i^{\ast})
$$

is attained only by $\ast$. The coefficient at either endpoint of $c_{\ast} H_{\ast}$ equals $(-1)^g$ by multiplication of the extreme terms. In particular $B<10t^4 N^{1/3}$.

### Allocating integer weights

For every integer $T\ge64t^{12}$ there are integers $w_v\ge1$ satisfying

$$
 \sum_v w_v c_v=T,\qquad w_{\ast}=1. \tag{10}
$$

First subtract one copy of every $c_v$. This costs at most $32t^{10}$. The numbers $c_v$ with $v\ne\ast$ have gcd one. Indeed any prime of $d$ can be avoided in every group, and its own group still permits two choices, at least one leading to a vector other than $\ast$.

Order those numbers $c_1,\ldots,c_l$ by the number of larger choices, smallest count first. Even when numerical values coincide, keep their choice vectors distinct. Each vector after the first has an earlier neighbor differing in one coordinate. Write $g_i=\gcd(c_1,\ldots,c_i)$. Since the earlier neighbor divides $c_i$ times the square of a replaced prime, $g_{i-1}/g_i\le t^2$. Descending from $i=l$ to 2, subtract between zero and $g_{i-1}/g_i-1$ copies of $c_i$ to make the remaining sum divisible by $g_{i-1}$. This is possible since the incoming sum is divisible by $g_i$. These steps cost at most $30t^{12}$, less than the available $64t^{12}-32t^{10}$. Use the resulting nonnegative multiple of $c_1$ to finish (10).

### Realization for every even denominator in (3)

Use (10) with $T=b/2$, and define

$$
 H=\frac2b\sum_v w_v c_v H_v,\qquad
 F=1-\tfrac12(z^a+z^{-a})H,\qquad a=(N-d)/2 .
$$

This convex combination for $H$ ensures $F\ge0$ on the circle. At an $N$th root a zero requires $z^a=1$ and $H=1$. Since $\gcd(a,N)=d$, the primitive $d$th roots are precisely the zeros. The values at the trivial and prime orders are one.

Put $h=a-B$. We have

$$
 N/2-h=d/2+B<11t^4N^{1/3}<N^{0.335}.
$$

For the last step use $4/(k-2)<1/2000$, $15<N^{1/1000}$ from $N\ge3^k$, and $1/3+1/2000+1/1000<0.335$. The two translated intervals of exponents about $a$ and $N-a$ thus avoid zero. Only $c_{\ast}H_{\ast}$ at the earlier center reaches lag $h$, so $f_0=1$ and $f_h=(-1)^{g+1}/b$. All denominators divide $b$, and this first nonzero lag forces equality. Section 2 gives the realization.

In particular $N-1$ itself is permitted since $N-1\ge3^k-1>128(3k)^{12}$ in the stated range, by the inequality at its lower endpoint and comparison of successive ratios. Taking the smallest power of two at least $128t^{12}$ gives an exact denominator below $256t^{12}$.

## 6. The odd denominator construction

The symmetric translated terms in Section 5 naturally give a factor of two. For odd $b$ we introduce one term of odd weight. Two additional oscillations keep the resulting eigenvalues positive on the discrete grid where needed.

Use the groups and choice vectors of Section 5 and put

$$
 L=\left\lceil (N/d)^{1/3}\right\rceil,\qquad
 C=64t^4,\qquad b\ge2^{26}t^7 L\quad\text{odd}.
$$

At an $N$th root $z$ put $z^a=e^{i\theta}$, $|\theta|\le\pi$. Thus $z^d=e^{-2i\theta}$.

### The term of odd weight

Choose integers $u,v$ with $ur+vs=1$, $|u|\le s$, $|v|\le r$ by taking a positive inverse of $r$ modulo $s$ below $s$. Put

$$
 P_p(z)=p-\sum_{j=0}^{p-1}z^{jd/p},\qquad
 W(z)=1-|1-uP_r(z)-vP_s(z)|^2.
$$

This real-valued integral Laurent polynomial has radius at most $d$, since the polynomial inside the squared modulus uses exponents between zero and $d$. Its sum of absolute coefficients is at most $1+(1+4t^2)^2<C$. It satisfies $W\le1$ on the unit circle, $W(1)=0$ and $W=1$ at primitive $d$th roots. It may be negative.

Define

$$
 \alpha(z)=-\sum_{j=1}^{(d-1)/2}z^{-j},\qquad
 A(z)=2\Re(z^a\alpha(z))W(z).
$$

This has integral Laurent coefficients and $|A|\le Cd$. At primitive $d$th roots $A=1$. For $\cos\theta\ge0$ we claim

$$
 A\le\cos\theta+3Cd|\theta|. \tag{11}
$$

Indeed $2\Re\alpha=1-D_d$ where $D_d(z)=\sum_{|j|\le(d-1)/2}z^j$. From $W(1)=0$, telescoping each Laurent power gives $|W(z)|\le Cd|1-z|$. Consequently

$$
 |W D_d|\le Cd|1-z^d|\le2Cd|\theta|.
$$

In the real-part expansion the sine term costs at most $Cd|\theta|$ and $W\cos\theta\le\cos\theta$. This proves (11), including at $z=1$.

### Weights and positivity

Subtract (10) at $64t^{12}$ from (10) at $64t^{12}+1$ to obtain signed integers $\delta_v$ with

$$
 \sum_v \delta_v c_v=1,\qquad
 \sum_v |\delta_v|c_v\le129t^{12}.
$$

Set $n=\lfloor b/(64c_{\ast})\rfloor$. Choose positive integers $m_v$ such that

$$
 \begin{aligned}
  2\sum_v m_v c_v+4(n+1)c_{\ast}+1&=b,\\
  m_v&\ge1+Cd|\delta_v|+2(n+1)[v=\ast].
 \end{aligned} \tag{12}
$$

To see that these constraints fit, $L\ge t^{(k-5)/3}>t^{20}$, so $b>2^{26}t^{27}$. Setting the $m_v$ to their lower bounds costs in the first line at most

$$
 64t^{10}+258Cd t^{12}+8(n+1)c_{\ast}+1<b/2.
$$

Indeed $c_{\ast}\le t^{10}$, $8nc_{\ast}\le b/8$ and $258Cd t^{12}\le16512t^{19}$. The remainder is even and exceeds $128t^{12}$, so (10) applied to half of it completes the allocation. Also $4nc_{\ast}\ge b/16-4c_{\ast}\ge b/32$.

Define $F=1-G/b$ on the grid by

$$
 \begin{aligned}
 G={}&\sum_v c_vH_v(2m_v\cos\theta+\delta_v A)\\
     &+4c_{\ast} H_{\ast}\cos\theta\big(n\cos(2L\theta)+\cos(2(L+1)\theta)\big).
 \end{aligned}
$$

Use $(z^a+z^{-a})/2$ for the first cosine and $(z^{jd}+z^{-jd})/2$ for $\cos(2j\theta)$. Thus $G$ has a symmetric integral Laurent expression, since the factors two and four clear all these halves. It is zero at the trivial and prime orders. At primitive $d$th roots it is $b$ by (12).

If $\cos\theta<1/2$, the terms with $m_v$ contribute at most $\sum_v m_v c_v<b/2$. Thus

$$
 G\le b/2+129Cd t^{12}+4(n+1)c_{\ast}<b.
$$

If $\cos\theta\ge1/2$, the coefficient of each $c_vH_v$ is positive, including after combining the two extra oscillations into the starred coefficient. Indeed these can reduce that coefficient by at most $4(n+1)\cos\theta$, leaving at least

$$
 2\cos\theta(1+Cd|\delta_{\ast}|)-Cd|\delta_{\ast}|\ge1 .
$$

Therefore replacing every $H_v$ by one is an upper bound. At $\theta=0$ it gives $b-1+A\le b$ and the replacement is strict at every proper divisor order of $d$. For $\theta\ne0$, after replacement the signed term is exactly $A$. Use (11) and (12), dropping the nonnegative loss from the last cosine, to get

$$
 b-G\ge b(1-\cos\theta)+\frac b{64}(1-\cos(2L\theta))-3Cd|\theta|.
$$

For $|\theta|\ge1/L$ the first term is at least $b|\theta|/(8L)$, by $1-\cos x\ge x^2/8$ for $|x|\le\pi$. For $0<|\theta|<1/L$ the second is at least $bL^2\theta^2/128$. The spacing of nonzero angles is at least $2\pi d/N\ge1/L^3$, so this is at least $b|\theta|/(128L)$. In both cases $b>384CdL$ suffices for strict positivity of $F$, and follows from (3).

### The first failed lag

The term with $A$ extends the exponents about the two centers by at most $d+(d-1)/2$ beyond radius $B$. The outer cosine extends them by $(L+1)d$, strictly farther. Thus

$$
 h=a-B-(L+1)d,\qquad
 N/2-h<15t^4 N^{1/3}<N^{0.335}.
$$

Here $(L+1)d\le3dN^{1/3}$. Only the extreme term of the outermost shift at the earlier center contributes at $h$. The two half-sums cancel the factor four there, giving coefficient $(-1)^g$ in $G$. Neither translated interval meets zero. This proves $f_0=1$, $|f_h|=1/b$ and the exact denominator. The rank and vertex assertions follow as in Section 5. This completes Theorem 1.

For fixed $r,s,t$ the constructed odd case has $w=d+2B+2(L+1)d$ bounded above and below by positive multiples of $N^{1/3}$. In this regime Theorem 2 gives $bw\tan(\pi w/N)\ge1$ for any odd clearing denominator. Since $\tan x\le2x$ for small nonnegative $x$, one has $b\gg N/w^2\gg N^{1/3}$. This matches the power of $N$ in (3). It gives no assertion that an infinite arithmetic family with fixed initial primes exists.

For any prescribed finite set of primes one may take a sufficiently high power of an odd prime outside the set as $b$. All pairings in the resulting shift-stable module are then integral at the prescribed primes. The orbit is chosen after specifying the set. By contrast, any one rational pairing integral at every prime is an integer.

## 7. Subgroup sums and full rank

We prove Theorem 3. Suppose the rank is below $N$. For $e\mid N$ let

$$
 G_e=\sum_{j\equiv0\bmod e} f_j
     =\frac1e\sum_{z^e=1} F(z)
     =\frac eN\left\|\sum_{j=0}^{N/e-1}u_{ej}\right\|^2 .
$$

The spectral average follows from root-of-unity orthogonality. Each difference occurs $N/e$ times in the squared norm on the right. When (6) holds, the denominator of $G_e$ divides $N/e$ but is also coprime to $N$. Thus $G_e$ is integral. By (9) and the hypothesis on the secant, all eigenvalues are nonnegative and strictly below $2+1/N$. At least one entry of the average is one, so

$$
 0<eG_e\le 1+(e-1)(2+1/N)<2e .
$$

Hence $G_e=1$ for every tested divisor. Trivial and prime divisors already satisfy this by (1).

### Locating a missing order

Take a missing order $d$. It is composite by (1). At the samples $x_j=\pi j/N$ the function $A$ of Section 4 gives

$$
 F(e^{2\pi i j/N})=1+(-1)^j A(x_j).
$$

If $d=N$, the samples at 1 and 2 are both missing since $N$ is odd. Their opposite signs give $2\arcsin(1/M)\le\pi w/N$, contradicting (9) and $w<N/3$. Thus $d<N$. Let $y$ be the largest prime factor of $N$ outside $d$. Choose integers $a,c$ with $ay-cd=1$. The samples at $aN/d$ and $cN/y$ have orders $d$ and $y$, respectively, and angular separation $\pi/(dy)$. The corresponding values of $A$ have absolute values one and zero. By (9),

$$
 \pi/2-\pi w/N\le\pi w/(dy),\qquad dy\le Y. \tag{13}
$$

### The divisibility test

For any **prime** $q\mid d$ put $s=d/q$. The integer polynomial $bF$ is divisible by $\Phi_d$. The single-factor reduction in Section 4 gives $bF(\eta)\in q\mathbb Z[\eta]$ for every primitive $s$th root $\eta$. If every composite divisor of $s$ is tested, Möbius inversion gives

$$
 \sum_{\operatorname{ord}(\eta)=s}F(\eta)
 =\sum_{e\mid s}\mu(s/e)eG_e=\varphi(s).
$$

Therefore $q\mid b\varphi(s)$, since a rational algebraic integer is integral. This is impossible since $q\nmid b$ and every prime $p\mid s$ satisfies $p-1\mid N-1$, so $q$ divides none of the factors of $\varphi(s)$. In particular a missing pair needs no subgroup tests to obtain a contradiction.

Choose $q$ largest in $d$. As $P$ is either $q$ or $y$, $qy\ge Pr$. Thus $s\le Y/(Pr)$ and (6) covers every needed test. This proves the first cutoff. More economically, for each possible proper composite missing $d$ satisfying (13) one may choose just one prime $q\mid d$ and require (6) only on the composite divisors of $d/q$. The union of those lists suffices.

### The sharper cutoff

For completeness we give the prime size estimate behind the improvement. Let $Q<P$ be the last two primes and $R=N/(QP)$. Let $D(R)=\sum_{p\mid R}R/p$ over prime divisors and $c=mR-D(R)$. Both rows in (2) give positive integers $u,v$ with

$$
 PR-1=Q(Q-1)u,\qquad QR-1=P(P-1)v.
$$

Expanding the index equation gives

$$
 cQP=R(Q+P)-1,\qquad cP=R+(Q-1)u,\qquad cQ=R+(P-1)v.
$$

In particular $0<v<c$. For $g=\gcd(Q-1,P-1)$ these identities imply $c\equiv 2R-1\equiv R\pmod g$, so $g\le c-1$. Subtracting gives $(c+v)(P-1)=(c+u)(Q-1)$. Hence $(Q-1)/g\mid c+v$ and $Q\le1+(c-1)(2c-1)<2c^2$. Since $c<2R/Q$, this implies $Q^3<8R^2$. Together with $P^2<2QR$ we get $QP<4R^{3/2}$, or $Q<4^{1/5}N^{3/10}<2N^{3/10}$.

In the range $0<w<2N^{0.335}$ and $k\ge8146$, $N\ge3^k$ gives $w<N/3$, $\sec(\pi w/N)-1<1/N$ and $Y<5N^{0.335}$. Here one can use $\sec x-1\le x^2$ for $0\le x\le1$. A missing order must have at least three prime factors. If at most two primes lie outside it, the bounds on $Q$ and $P$ give

$$
 d> N^{11/30}/4>5N^{0.335},
$$

contradicting (13). Thus both $q$ and $y$ are at least $t$, and $qy\ge Pt$. This gives the cutoff $Y/(Pt)$. In particular no subgroup norm test is needed if $Y<Prst$, because the cutoff is then strictly below the least composite divisor $rs$.

## 8. What remains undetermined

In Theorem 1 take $b=N-1$, so the denominator is coprime to $N$. Each of the three pair divisors $e$ of $d=rst$ fails (6). Indeed the spectral values at the proper divisor orders of $e$ are one. If (6) held at $e$, then $G_e$ would be integral and the bound of Section 7 would force $G_e=1$. The missing order $d$ would then force the remaining prime $d/e$ to divide $(N-1)\varphi(e)$. This contradicts the shifts. Thus even the subgroup sums associated with the smallest three primes distinguish a window from the full-rank conclusion.

The constructions preserve all the individual vertex pairings, the exact period and long orthonormal windows. They give no reason that a hypothetical arithmetic support must supply all the integral subgroup lengths. Conversely, no argument here removes the rank defect solely from local integrality of the correlations at primes dividing $N$.

---

Prepared with substantial AI assistance in the mathematics, writing, and internal checks. This preprint has not undergone independent human peer review. The [formal index](../lean/README.md) describes the scope of the Lean proofs.
