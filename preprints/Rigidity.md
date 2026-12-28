# Rigidity of unit vectors in integral lattices of residue classes

**Muad’Dib** · 28 December 2026 · Preprint v1


**Abstract.** Let $N$ be an odd squarefree composite integer. We study a configuration of $N$ vectors indexed by the residue classes modulo $N$, in which each prime divisor contributes a fixed cost to the squared distance when the two residue classes differ modulo that prime. Under signed congruences on the prime cofactors, the configuration has an integral realization of rank $1+\sum_{p\mid N}(p-1)$. A transitive isometric action and one unit vector pairing nontrivially with the vertex sum force a standard orthogonal summand of rank $N$ with explicitly determined coordinates. If translations are available on every digit except the largest, and all standard unit profiles outside one slice occur, one further unit with nonzero pairing recovers the entire missing slice. With positive cofactor signs, two tests on column moments force $N$ orthogonal units without a group action. We give a second criterion using one aggregate comparison and show that omitting any one of the tested primes can defeat both criteria. The results apply to the Agoh–Giuga problem, but a composite satisfying the power-sum congruence is neither constructed nor excluded.

## 1. Prime cofactors and distances

Let $S$ be the prime divisors of an odd squarefree composite $N$. Write $k=|S|$ and $e_p=N/p$. The Chinese remainder theorem identifies the labels with a product of finite sets,

$$
 \Omega=\mathbb Z/N\mathbb Z
       =\prod_{p\in S}\mathbb F_p.
$$

Write $x_p$ for the digit of $x$ at $p$, and $[E]$ for the indicator of a condition $E$. Throughout we assume that there are signs $\sigma_p\in\{1,-1\}$ such that

$$
 e_p\equiv\sigma_p\pmod p \qquad (p\in S).
 \tag{1}
$$

Define

$$
 b=\sum_{p\in S}\frac{\sigma_p}{p}-\frac1N,
 \qquad
 X_{yx}=\sum_{p\in S}\sigma_p[y_p=x_p]-b.
 \tag{2}
$$

The numerator $Nb$ vanishes modulo every $p\mid N$ since $\sigma_p e_p\equiv1\pmod p$. Thus $b$ is an integer. Every row and every column of $X$ sums to one.

For $x,y\in\Omega$ put

$$
 W(x,y)=\sum_{p\in S} e_p[x_p\ne y_p],
 \qquad
 c_* = \frac1N+\sum_{p\in S}e_p(1-1/p).
$$

We consider vertices $v_x$ in a finite-dimensional real inner product space satisfying

$$
 \langle v_x,v_y\rangle=c_*-W(x,y).
 \tag{3}
$$

A **unit** is a vector of squared norm one. Write $Z=\sum_x v_x$. We call a unit **coupled** if its pairing with $Z$ is nonzero and **normalized** if that pairing is one. Its **profile** is the list of its pairings with all $v_x$. A positive integral lattice is a finite-rank lattice with positive definite inner product taking integer values on all pairs of lattice vectors. We use its real span as its ambient space. A lattice isometry is a linear isometry carrying the lattice onto itself.

**Proposition 1.** The Gram matrix in (3) is $X^{\mathsf T}X$. The vertices span a space of dimension

$$
 n=1+\sum_{p\in S}(p-1)<N,
$$

and $\|Z\|^2=N$. Their integral span is a positive integral lattice of rank $n$.

**Proof.** In $\mathbb R^\Omega$ with its ordinary dot product let $w_{p,j}$ denote the indicator of $y_p=j$ and let $\mathbf1$ be the constant vector. The column indexed by $x$ is

$$
 \frac{\mathbf1}{N}
 +\sum_p\sigma_p\left(w_{p,x_p}-\frac{\mathbf1}{p}\right).
 \tag{4}
$$

The centered functions of different digits are orthogonal by independence under uniform counting. At digit $p$ the inner product of two centered indicators is $e_p([x_p=y_p]-1/p)$. Summation gives (3), and the vertex sum is $\mathbf1$.

Differences of columns differing only at $p$ give the differences of its indicators up to sign. Together with the vertex sum they span all the indicators. Thus the column span consists of the constants and the mutually orthogonal spaces of centered functions of individual digits. Its dimension is $n$, strictly less than $\prod_p(1+(p-1))=N$ by expansion. The column lattice lies in $\mathbb Z^\Omega$. In any other realization the map taking each vertex to its column is an isometry of the spans, since the squared norm of each linear combination is fixed by the Gram matrix. This also transports the integral span. $\square$

We use the same notation $w_{p,j}$ inside any vertex span $V$ via this identification. In particular $Z$ corresponds to $\mathbf1$ and

$$
 v_x=\sum_p\sigma_p w_{p,x_p}-bZ.
 \tag{5}
$$

The half squared distances in (3) are $W(x,y)$. For context, suppose that all signs are positive and that $p-1\mid N-1$ at every prime. Then

$$
 W(x,y)\equiv(x-y)^{N-1}\pmod N.
$$

Indeed both sides reduce at each $p$ to the indicator of unequal $p$-digits.

For a composite integer $N$, oddness, squarefreeness, positive signs in (1) and all the shift divisibilities together are equivalent to the power-sum congruence

$$
             \sum_{x=0}^{N-1}x^{N-1}\equiv-1\pmod N.
 \tag{6}
$$

Indeed, start with any composite satisfying (6). At each prime $p\mid N$ every residue occurs $e_p$ times. The sum over the nonzero field elements is $-1$ if $p-1\mid N-1$ and zero otherwise, by the geometric sum in the cyclic multiplicative group. Hence the shift divisibility and $e_p\equiv1\pmod p$ both hold. This forces squarefreeness. An even composite would now have an odd prime divisor whose even predecessor divides the odd integer $N-1$. Conversely the local sums give (6) by squarefreeness. With positive signs the integer $b$ of (2) equals

$$
              m=\frac{\sum_p e_p-1}{N}\ge1 .
$$

None of the lattice arguments below requires the shift divisibilities. We keep (1) signed for the orbit results, and use the positive signs in the moment criteria.

## 2. What a normalized unit sees

Let $u$ be a normalized unit with integral vertex pairings, possibly outside $V$. Define

$$
 f_p(j)=\langle u,w_{p,j}\rangle .
$$

**Lemma 2.** Each $f_p$ is an integer list of sum one. If $P_V$ denotes orthogonal projection onto $V$, then

$$
 N\|P_Vu\|^2
   =1+\sum_p\left(p\sum_j f_p(j)^2-1\right)\ge n .
 \tag{7}
$$

Equality holds exactly when the profile of $u$ is one row of $X$.

**Proof.** The sum of each list is $\langle u,Z\rangle=1$. The differences of its entries are integral by single-digit differences of vertices. Thus each list has a common fractional part $h_p/p$ with $h_p$ integral. Equation (5) and integrality of a vertex pairing imply that $\sum_p\sigma_p h_p/p$ is integral. Multiplying by $N$ and reducing at each prime gives $p\mid h_p$.

The constant projection has squared norm $1/N$. The indicators at digit $p$ are orthogonal of squared norm $e_p$, and their sum is $Z$. Consequently the projection onto the centered part at that digit has squared norm

$$
       \frac1{e_p}\sum_j f_p(j)^2-\frac1N .
$$

This proves (7). Equality holds if and only if each list has squared norm one. Its sum then forces it to be a single indicator with coefficient one. These choices give a label $y$ and (5) gives profile $X_{yx}$. Conversely the coordinate unit at $y$ in the column model has precisely these lists, and its profile determines its projection onto $V$. $\square$

Distinct normalized units with integral mutual pairings are orthogonal. Indeed the only possible nonzero inner products are $1$ and $-1$, forcing equality or opposition, and opposition is incompatible with normalization. The same argument works for distinct units with strictly positive pairings with $Z$.

**Lemma 3.** Suppose $N$ distinct normalized units have integral mutual and vertex pairings. Then their sum is $Z$, their span contains $V$, and every profile is a row of $X$. For each digit $p$ and each $j\in\mathbb F_p$, exactly $e_p$ of those rows, counted with multiplicity, have label $y_p=j$.

**Proof.** The units are orthonormal. Projection of $Z$ onto their span has squared norm $N=\|Z\|^2$, so $Z$ is their sum. Summing (7) over the units yields a lower bound $n$ on the sum of their squared projection lengths. Summing Bessel’s inequality over an orthonormal basis of $V$ gives the upper bound $n$. Equality forces every basis member of $V$ into the unit span and equality for each unit in (7).

The sum of the profiles is $\langle Z,v_x\rangle=1$ at every $x$. Varying only $x_p$ shows that the numbers of occurrences of each $p$-digit are equal, since $\sigma_p\ne0$. Their sum is $N$. $\square$

If the units lie in a positive integral lattice, they split off a standard orthogonal summand. Indeed subtracting the projection onto their span from a lattice vector subtracts an integral combination of the units. Determining whether every row occurs exactly once requires a further argument.

## 3. A transitive action forces the full coordinate lattice

**Theorem 4.** Let a group act by isometries of a positive integral lattice containing the vertices (3), and transitively on $\Omega$, with $g v_x=v_{gx}$. If the lattice contains one coupled unit, then after orienting that unit to have positive pairing with $Z$, its orbit is an orthonormal basis of a standard summand $\mathbb Z^N$ containing all the vertices. In suitable labels the vertex coordinates in this basis are exactly (2). The minimum possible rank under these hypotheses is $N$.

In particular this applies when one lattice isometry acts on vertex labels by addition of one modulo $N$.

**Proof.** The group fixes $Z$. The distinct translates of the oriented unit are orthonormal, so its orbit is finite. Let $d$ be its size, $t$ the common positive integral pairing with $Z$, and $Y$ the sum of the orbit. All values $\langle Y,v_x\rangle$ are the same integer $c$ by transitivity. Hence

$$
                 Nc=dt,\qquad dt^2\le N ,
$$

the second inequality coming from projection of $Z$. Since $c>0$,

$$
                 N\le Nc=dt\le dt^2\le N .
$$

Thus $d=N$, $t=1$ and Lemma 3 applies.

Each permutation induced by the group preserves $W$. Since $W(x,y)$ modulo $p$ equals $e_p[x_p\ne y_p]$ and $p\nmid e_p$, equality of $p$-digits is preserved in both directions. Each such permutation therefore acts separately on the digit sets, and $X_{gy,gx}=X_{yx}$. The rows of $X$ are distinct, as can be seen by varying a digit on which two labels differ. Transitivity now carries the profile of any one orbit member through all $N$ rows. This gives the asserted basis and coordinates. The standard coordinate realization with the coordinate units and label translations attains rank $N$. $\square$

## 4. Recovering one missing slice from one extra unit

Assume $k\ge3$. Let $P=\max S$, $E=N/P$, and $H=\prod_{p\ne P}\mathbb F_p$ acting additively on all digits except the $P$-digit. A slice consists of the $E$ labels with one prescribed $P$-digit. Suppose that $H$ acts by isometries on a positive integral lattice containing the vertices, with the indicated action on their labels.

**Theorem 5.** Suppose that for every $y$ with $y_P\ne0$ there is a unit whose profile is $X_{yx}$. Choose one such unit for each of these $N-E$ labels. If there is any further coupled unit, distinct up to sign from the chosen ones, then the lattice contains a standard orthogonal summand $\mathbb Z^N$ with all the vertices and every row of $X$ represented exactly once by its coordinate units. In particular a lattice isometry translating the vertex labels by one exists.

Without a further coupled unit the indicated $N-E$ profiles can all be realized in rank

$$
                N-E+1+\sum_{p\ne P}(p-1)<N.
 \tag{8}
$$

This is the least rank for those profiles. At any rank below $N$, at most $N-E$ normalized units are possible under the stated $H$-action, even without specifying their profiles.

**Proof.** Orient all coupled units by positive pairing with $Z$. They form an orthonormal family. Consider one orbit of size $E/h$ with stabilizer of size $h$. Its common integral pairing $t$ with $Z$ is a multiple of $h$, since the profile is constant on stabilizer orbits of labels, each of size $h$. Its contribution to the sum of squared pairings with $Z$ is

$$
                       (E/h)t^2\ge Et .
$$

The sum over all orbits is at most $N=PE$. Every normalized orbit has size $E$. In rank below $N$ the count of normalized units is therefore at most $(P-1)E$.

The prescribed units are normalized by the row sums. They give at least $P-1$ normalized orbits. Those orbits contribute at least $(P-1)E$ to the sum of squared pairings. An orbit with $t\ge2$ would contribute another $2E$ or more, exceeding $N$. Thus any further coupled unit, after orientation, must be normalized. The number of normalized units is then a multiple of $E$ strictly greater than $(P-1)E$ and at most $N$, so it equals $N$. Lemma 3 now applies. Each nonzero $P$-digit already occurs exactly $E$ times among the prescribed profiles. The remaining $E$ units all have $P$-digit zero. Acting on any one of them by $H$ gives all $E$ profiles of that slice, since its labels form one free orbit. Permuting the resulting coordinate units by addition of one, and fixing the orthogonal complement, gives an integral lattice isometry translating the vertices.

For the minimum rank use the standard column model and adjoin just the coordinate units with $y_P\ne0$. This lattice is $H$-stable. Restricting its real span to the omitted slice has kernel the whole coordinate space on the retained slices. Its image consists of the constants and all centered functions of individual remaining digits, so has dimension $1+\sum_{p\ne P}(p-1)$. This proves (8), with strictness because $E$ has at least two prime factors. In any other realization the joint Gram of the chosen units and the vertices is the same, since the profiles are prescribed and the units orthonormal. Hence their span has that same dimension. $\square$

For example, $N=105$ has signs $(-1,1,1)$ at $3,5,7$ and $b=0$. The vertex rank is 13. Retaining the 90 profiles with nonzero 7-digit gives rank $90+1+2+4=97$. A further coupled unit in the same lattice with the stated action would force rank at least 105. This example uses a negative sign at 3 and does not satisfy (6).

## 5. Two column moments without a group action

For the rest of the paper assume all signs positive. Put $q=\min S$, $B=N/q$ and $T=(B-1)/q$. The row at $q$ makes $T$ integral, and $b=m$. With only two primes the smaller one could not be one modulo the larger, so $k\ge3$.

Let $u_1,\ldots,u_d$ be a nonempty family of distinct normalized units in a positive definite space containing the vertices (3). Require their mutual pairings and all pairings with the vertices to be integral. We impose no prescribed profiles or action on the family. Write

$$
 C_j(x)=\sum_{i=1}^d\langle u_i,v_x\rangle^j,
 \qquad j=1,2.
$$

Separate $x=(a,y)$ into the $q$-digit and the remaining digits $y$ in a grid $\mathcal Y$ of size $B$. Let $0$ denote the all-zero tuple and let $y_{p,j}$ be zero except for the digit $j$ at $p\ne q$.

**Theorem 6.** Choose $a,c\in\mathbb F_q$ maximizing and minimizing $C_1(b',0)$ over $b'\in\mathbb F_q$, respectively. Ties can be resolved arbitrarily. Define

$$
 L(y)=C_2(a,y)-C_2(c,y),\qquad
 W_2=\sum_{y\in\mathcal Y}L(y).
$$

Then $d=N$ if and only if

$$
                      B\mid d,\qquad B^2\mid W_2 .
 \tag{9}
$$

The comparison can be evaluated using only the tuples $0$ and $y_{p,j}$. Alternatively, the following two pointwise tests together imply $d=N$.

1. $C_1$ is constant modulo $B$ over all labels.
2. At $y=0$ and all $y_{p,j}$, the value of $C_2(b',y)$ modulo $B$ is independent of $b'$.

Neither criterion requires congruences modulo $q$.

### Projection onto the family

Let $F_{p,j}$ be the column vector with entries $\langle u_i,w_{p,j}\rangle$. Its entries are integers by Lemma 2. For the least prime abbreviate $F_a=F_{q,a}$ and put

$$
 g_a=\sum_i(F_a)_i,\qquad \lambda_a=\|F_a\|^2.
$$

The $u_i$ are orthonormal. Denote by $\Pi$ the orthogonal projection onto their span. Then

$$
 \sum_a g_a=d,\qquad |g_a|\le\lambda_a\le B,
 \qquad \lambda_a\equiv g_a\pmod2.
 \tag{10}
$$

The middle inequalities use $|z|\le z^2$ for integers and $\|w_{q,a}\|^2=B$. If $\lambda_a=B$, then $\Pi w_{q,a}=w_{q,a}$ and $g_a=\langle w_{q,a},Z\rangle=B$. In particular $g_a=-B$ is impossible. Bessel's inequality also gives $d\le N$.

### The single sum

Write $v_{(a,y)}=w_{q,a}+h_y$. By (5),

$$
 \sum_{y\in\mathcal Y} h_y
   =\left(\sum_{p\ne q}B/p-mB\right) Z=-TZ .
$$

The vector $h_y$ depends only on $y$. Thus the differences of $C_1$ in the $q$-digit are the corresponding differences of $g_a$. Expanding the two squared projection norms gives

$$
          W_2=B(\lambda_a-\lambda_c)-2T(g_a-g_c).
 \tag{11}
$$

Moreover $L(y)$ is a sum of single-digit functions and a constant, since the common squared term in $h_y$ cancels. Summing these functions gives

$$
 W_2=B L(0)+\sum_{p\ne q}\frac Bp
           \sum_{j=1}^{p-1}\big(L(y_{p,j})-L(0)\big).
 \tag{12}
$$

Suppose (9) holds. Since $\gcd(2T,B)=1$, equation (11) gives $B\mid g_a-g_c$. The difference between the maximum and minimum belongs to $[0,2B)$, so it is zero or $B$. If it is zero then $q\mid d$ by (10). Together with $B\mid d$ and $0<d\le N$ this gives $d=N$.

If $g_a-g_c=B$, (11) gives $\lambda_a-\lambda_c\equiv2T\pmod B$. This difference is odd by (10) and belongs to $[-B,B]$. Since $0<2T<B$ and $B$ is odd, it must be $2T-B$. Therefore $g_a\le\lambda_a\le2T$. The minimum is $g_a-B$, so

$$
              d\le qg_a-B\le 2qT-B=B-2,
$$

contradicting $B\mid d$ and $d>0$. Conversely, if $d=N$, all $g_a$ equal $B$ by (10), and all $\lambda_a$ equal $B$. Equation (11) then gives $W_2=0$.

### The pointwise tests

Assume conditions 1 and 2. Summing $C_1$ over all labels gives $d$, hence $B\mid d$. All $g_a$ are congruent modulo $B$ and their sum is $d$, so $B\mid g_a$ because $q$ is invertible modulo $B$. By (10) each $g_a$ is either zero or $B$. At least one equals $B$.

Suppose $d<N$. For this separate argument take new labels $a,c$ with $g_a=0$ and $g_c=B$. Fix $p\ne q$ and put $H_j=F_a^{\mathsf T}F_{p,j}$. This list has sum zero, and

$$
              F_c^{\mathsf T}F_{p,j}=B/p
$$

because $\Pi w_{q,c}=w_{q,c}$. Comparing the difference of second moments between $a$ and $c$ at $y_{p,j}$ and at zero leaves $2(H_j-H_0)$. Thus all $H_j$ are congruent modulo $B$ since $B$ is odd.

If the list is nonconstant, at least $p-1$ unordered pairs differ, as seen by separating the minimum entries from all others. Each nonzero difference has magnitude at least $B$. The $p$ indicators $w_{p,j}$ are orthogonal and have squared norms $N/p$. Applying Bessel’s inequality to $\Pi w_{q,a}$ gives

$$
 (p-1)B^2
 \le \sum_{j<l}(H_j-H_l)^2
 =p\sum_j H_j^2
 \le N\lambda_a\le qB^2 .
$$

This is impossible because $p-1>q$. Hence $H_j=0$ for all $j$ and all $p\ne q$.

The second-moment difference at zero is now

$$
       \lambda_a-B-2\sum_{p\ne q} B/p+2mB.
$$

It vanishes modulo $B$. Multiplying by $q$ and using $qT=B-1$ gives $q\lambda_a\equiv2\pmod B$. Write $q\lambda_a=2+jB$. Since $0\le\lambda_a\le B$ and $B>2$, we have $0\le j\le q-1$. Reduction modulo $q$ uses $B\equiv1\pmod q$ and forces $j=q-2$. But $j$ and $B$ are both odd, contradicting the evenness of $\lambda_a$ in (10). This proves Theorem 6. $\square$

## 6. Sharpness at every tested prime

**Theorem 7.** Fix any prime $p\mid B$. Under the arithmetic assumptions of Section 5 there is a positive integral lattice of rank $B+n-1<N$ containing the vertices and $d=B$ normalized units. For this family the first moment is constant modulo $B$. Its second-moment difference between the slice at zero and any other slice is independent of the remaining digits and equals

$$
              \Delta=\left(p-2\left\lceil p/q\right\rceil\right)B/p .
 \tag{13}
$$

Thus the pointwise second-moment test can hold everywhere modulo $B/p$ and fail at $p$. In (9), $B^2/p$ can divide $W_2$ while $B^2$ does not. A different choice of $p$ may require a different family.

**Proof.** Put $D=B/p$, $l=\lceil p/q\rceil$ and

$$
        R=lD-T=\frac{1+(ql-p)D}{q}.
$$

Since there is at least one prime other than $q,p$, we have $D>q$. The inequalities $1\le ql-p\le q-1$ give $2\le R<D$. Pair up the $q-1$ nonzero digits at $q$. Index the pairs by $t=0,\ldots,(q-3)/2$.

Regard $\mathcal Y$ as a $D$-by-$p$ grid, with columns indexed by the $p$-digit. We construct one integer array $z_t$ for each pair. Each array has zero row and column sums and squared norm $2R$. Their supports are pairwise disjoint.

For pair $t$ let $i=2t$ and $j=2t+1$ be private columns and let $p-1$ be a shared column. Use $R$ consecutive rows starting at $2t$ cyclically modulo $D$. On each row a symbol $(i,j)$ means a $+1$ in column $i$, a $-1$ in column $j$ and zeros elsewhere. If $R$ is even, alternate $(i,j)$ and $(j,i)$. If $R$ is odd, begin with

$$
             (p-1,i),\qquad (j,p-1),\qquad (i,j)
$$

and alternate opposite rows on the remaining even number of rows. These arrays have the stated sums and norms. Only the first two rows of the odd construction use the shared column, and those row pairs are disjoint since $q-1<D$. Each array is orthogonal to every function of a single digit in $\mathcal Y$, by the zero column sums for $p$ and the zero row sums for every other digit.

Let $U:V\to\mathbb R^{\mathcal Y}$ send $w_{q,0}$ to the constant one and the two indicators in pair $t$ to $z_t,-z_t$. For each remaining digit, send every centered function of that digit to its single copy on $\mathcal Y$. This defines $U$ since the span of the $q$ indicators and the centered individual remaining digit spaces form an orthogonal direct sum. Their images are also orthogonal across these spaces.

The $q$ indicators have Gram $B I_q$. On each nonzero pair the image Gram has eigenvalues $0,4R$, with $4R<4D<B$ because $p\ge5$. On the centered remaining digit spaces the squared norm shrinks by a factor $1/q$. Consequently the form

$$
          J(v,v')=\langle v,v'\rangle-\langle Uv,Uv'\rangle
$$

is positive semidefinite with kernel exactly $\mathbb R w_{q,0}$. Write $[v]$ for the class in the corresponding positive quotient. Embed the vertices by $v\mapsto(Uv,[v])$ in

$$
             \mathbb R^{\mathcal Y}\oplus (V/\ker J).
$$

Take the $B$ standard coordinate units of the first summand. Since $UZ=\mathbf1$ they are normalized. Each remaining digit indicator maps to the corresponding indicator on $\mathcal Y$, by writing it as its centered part plus $Z/r$ for its digit prime $r$. All unit-vertex pairings are therefore integral by (5). Together with (3) this gives an integral Gram on the chosen generators. Their integer span is discrete, since every nonzero lattice combination has squared norm at least one. They span the ambient space over the reals by the coordinate units and the vertex classes in the quotient. The resulting rank is $B+n-1\le2B+q-2<N$, using $\sum_{r\ne q}(r-1)\le B-1$ and $q\ge3$.

For fixed $y$ the vector of pairings with these units is $Uw_{q,a}+H_y$, where

$$
 H_y(z)=\sum_{r\ne q}[y_r=z_r]-m\qquad(z\in\mathcal Y).
$$

It has $\sum_z H_y(z)=-T$, and each $z_t$ is orthogonal to $H_y$. Thus $C_1(a,y)=B[a=0]-T$ and, for $a\ne0$,

$$
 C_2(0,y)-C_2(a,y)=B-2T-2R=(p-2l)D.
$$

Since $l\le(p+2)/3$ and $p\ge5$, the factor $p-2l$ lies strictly between zero and $p$. Because $p$ is coprime to $D$, the difference is nonzero modulo $p$. In the aggregate comparison $W_2=B\Delta$, so $B^2/p$ divides $W_2$ but $B^2$ does not. This proves the theorem. $\square$

## 7. Limits of the criteria

The orbit and recovery theorems use symmetry to determine which profiles occur. The moment criteria count units. In particular, even equality of the first two moments over the entire grid need not identify the individual labels of a family.

To see this, suppose the positive arithmetic hypotheses hold. Assign a multiplicity to each row of $X$ by

$$
      \nu(y)=1+\prod_{p\in S}([y_p=0]-[y_p=1]).
$$

These multiplicities are nonnegative and sum to $N$. Repeat or delete rows accordingly and use all coordinate units in the resulting space. The column Gram is unchanged. Indeed each term in a product of two column entries depends on at most two digits, so the perturbation sums to zero on an unused digit because $k\ge3$. The same argument applies to each first moment, and all coordinate units are still normalized. Some profiles occur twice and others disappear.

The rank-$n$ vertex lattice always exists under (1), while the transitive realization with a coupled unit exists in rank $N$. A contradiction from the arithmetic would require a reason that one of the stronger hypotheses holds already in a space of rank below $N$. That implication remains open.

---

Prepared with substantial AI assistance in the mathematics, writing, and internal checks. This preprint has not undergone independent human peer review. The [formal index](../lean/README.md) describes the scope of the Lean proofs.
