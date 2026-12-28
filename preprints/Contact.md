# Cyclotomic contact and a quadratic form for the Agoh–Giuga congruences

**Muad’Dib** · 28 December 2026 · Preprint v1


**Abstract.** We prescribe the values of a single integral polynomial at the nontrivial roots of unity of prime orders dividing $N$, together with its value at $1$. Contact of order one is equivalent to the divisibilities $p-1\mid N-1$. Order two is equivalent to both Giuga’s power-sum congruence and Agoh’s Bernoulli congruence. Order three is equivalent to primality. We also give a positive definite integral quadratic form with one variable per prime divisor and one additional variable. It represents one exactly when the order-two condition holds. Its integral representations of one, when they exist, form a single opposite pair. The results hold for every $N\ge2$. Whether existence at order two always implies existence at order three remains open.

## 1. Two criteria

Fix an integer $N\ge2$, let $S$ be its set of prime divisors, and put $e_p=N/p$ and $s_p=p-1$ for $p\in S$. Write $\Phi_p(X)=1+X+\cdots+X^{p-1}$. For an integer $r\ge1$, let $C_r(N)$ denote the existence of $F\in\mathbb Z[X]$ satisfying

$$
 F(1)=1,\qquad
 \Phi_p(X)^r\mid s_pF(X)-(N-1)\quad(p\in S).
$$

At every nontrivial $p$th root the prescribed value is $(N-1)/s_p$ and the first $r-1$ derivatives vanish. This description follows from simplicity of the roots and division by a monic polynomial.

**Theorem 1.** For all $N\ge2$ and $r\ge1$,

$$
 C_r(N)\quad\Longleftrightarrow\quad
 p^r(p-1)\mid N-p\quad\text{for every }p\in S.
 \tag{1}
$$

In particular, $C_1(N)$ is equivalent to $s_p\mid N-1$ for every $p\in S$. The condition $C_2(N)$ is equivalent to each of the congruences

$$
 \sum_{b=1}^{N-1}b^{N-1}\equiv-1\pmod N,\qquad
 N B_{N-1}\equiv-1\pmod N .
 \tag{2}
$$

For every $r\ge3$, $C_r(N)$ holds exactly when $N$ is prime.

Here $B_j$ are the Bernoulli numbers with $B_1=-1/2$. For a rational number $x$, the notation $x\equiv0\pmod N$ means $x=Nc/d$ with $c,d$ integers, $d>0$ and $\gcd(d,N)=1$.

The second criterion uses a quadratic form defined before either congruence is tested. Set

$$
 z_p=e_p(e_p+N-1),\qquad
 a_p=1+s_p\left(\left\lfloor\frac{N-2}{s_p}\right\rfloor+1\right),
$$

$$
 H=\sum_{p\in S}s_p z_p^2,\qquad
 c=\left\lfloor H/N\right\rfloor+1 .
$$

Thus $a_p$ is the least integer at least $N$ congruent to $1$ modulo $s_p$. Define

$$
 Q_N(\ell,x)=c \ell^2+
 \sum_{p\in S}s_p\big(a_p x_p^2+2\ell z_p x_p\big).
 \tag{3}
$$

**Theorem 2.** The form $Q_N$ is positive definite. It represents one over the integers if and only if $C_2(N)$ holds. In that case the complete list of representations is

$$
 \ell=\pm1,\qquad x_p=-\ell z_p/N\quad(p\in S).
$$

## 2. From the prime divisors to one polynomial

**Proof of (1).** Reduce the divisibility defining $C_r(N)$ modulo $\Phi_p$. The remainder $R_p$ of $F$ has integer coefficients and degree less than $p-1$ unless zero. Hence $s_pR_p=N-1$ as polynomials. This forces $s_p\mid N-1$, equivalently $s_p\mid N-p$. Evaluating the original divisibility at $1$ gives $p^r\mid p-N$. The factors $p^r$ and $s_p$ are coprime.

Conversely, write $N-p=b_p p^r s_p$. The polynomial

$$
 F_p=1+b_p\big(p^r-\Phi_p^r\big)
$$

has value one at $1$ and works at $p$. To combine the polynomials, take distinct primes $p,q$ and choose integers $i,j\ge0$ with $qj=pi+1$. Multiplication by $X-1$ verifies the identity

$$
 -X\Phi_p(X)\sum_{b=0}^{i-1} X^{pb}
 +\Phi_q(X)\sum_{b=0}^{j-1} X^{qb}=1 .
$$

Raising it to $2r-1$ shows that the two $r$th powers generate the unit ideal. The same holds for the product of any previously used powers and the next power, by multiplying Bézout identities. If $UA+VB=1$ for two such coprime moduli and $F_A,F_B$ are normalized solutions, then

$$
 F=VB F_A+UA F_B
$$

has the desired two reductions and $F(1)=1$. Induction gives the simultaneous witness. This proves (1).

At $r=1$ the factor $p$ already divides $N-p$. At $r=2$ the conditions become

$$
                 e_p\equiv1\pmod p,\qquad p-1\mid N-1 .
 \tag{4}
$$

The first condition alone excludes repeated prime factors.

## 3. The classical congruences

The prime-divisor criterion for the power sum goes back to Giuga [1]. Agoh studied the Bernoulli formulation [2], and Kellner proved the equivalence of the two formulations [3]. We include the reductions to specify the rational congruence and cover all boundary cases.

Put $n=N-1$. Modulo each $p\in S$, the sum in (2) is $e_p$ times the sum of the $n$th powers in $\mathbb F_p$, since adding the term at zero changes nothing. The latter sum is $-1$ when $p-1\mid n$ and zero otherwise, by summing a geometric progression on the cyclic group $\mathbb F_p^\times$. Thus the power-sum condition implies (4). Conversely (4) gives squarefreeness and the required congruences at every prime, which combine modulo $N$.

For the Bernoulli calculation define the numbers by

$$
 \frac{v}{\exp(v)-1}=\sum_{j\ge0}B_j\frac{v^j}{j!}.
$$

Fix an odd prime $p$. We show by induction that $pB_n$ has denominator prime to $p$ and for $n\ge1$ satisfies

$$
                 pB_n\equiv\sum_{b=0}^{p-1} b^n\pmod p .
 \tag{5}
$$

The integrality assertion starts with $B_0=1$. Comparing coefficients in
$\sum_{b=0}^{p-1}\exp(bv)=(\exp(pv)-1)/(\exp(v)-1)$ gives

$$
 \sum_{b=0}^{p-1} b^n
 =\sum_{j=0}^n\binom nj B_j\frac{p^{n+1-j}}{n+1-j}.
$$

The term with $j=n$ is $pB_n$. For $j<n$ put $h=n+1-j\ge2$. Since $p$ is odd, $h-v_p(h)\ge2$, where $v_p$ is the exponent of $p$ in an integer. Thus $p^h/h$ is divisible by $p^2$ in the rationals with denominator prime to $p$. By induction each of the earlier terms is divisible by $p$. This proves (5).

For odd $N$, multiplying (5) by $e_p$ gives the same local alternatives as for the power sum. Necessity again forces squarefreeness, and conversely divisibility at each $p$ combines modulo the squarefree product. For even $N>2$ the Bernoulli number in (2) vanishes because $v/(\exp(v)-1)+v/2$ is even. The shift at any odd prime divisor fails, and a power of two greater than two fails the first condition at two. At $N=2$ both congruences hold.

## 4. The third order and the open implication

Suppose $C_3(N)$ holds. Then $e_p\equiv1\bmod p^2$ for every $p\in S$. Every other cofactor is divisible by $p$, so squarefreeness gives

$$
                  N^2\mid\sum_{p\in S} e_p^2-1 .
$$

For composite $N$ this integer is positive, yet

$$
 \sum_{p\in S}\frac{e_p^2}{N^2}
 \le\sum_{i=2}^N\frac1{i(i-1)}=1-\frac1N<1 .
$$

This is impossible. For a prime the constant polynomial $1$ works at all orders. Higher orders imply order three, completing Theorem 1.

It follows that the assertion $C_2(N)\Rightarrow C_3(N)$ for every $N\ge2$ is equivalent to the Agoh–Giuga conjecture. The two witnesses may differ. For example, $1+(X-1)(X+1)^2$ works at $N=2$ through order two only, whereas $1$ works at every order. Another boundary case is $N=9$, where $4-\Phi_3$ gives order one but evaluation at $1$ rules out order two.

## 5. The rounded quadratic form

**Proof of Theorem 2.** Let $d=Nc-H$, so $1\le d\le N$. Completing squares gives

$$
 NQ_N(\ell,x)=d \ell^2+
 \sum_{p\in S}s_p\left((N x_p+\ell z_p)^2+N(a_p-N)x_p^2\right).
 \tag{6}
$$

This proves real positive definiteness since $a_p\ge N$, $d>0$ and the simultaneous vanishing of the displayed squares forces the zero vector.

Suppose $Q_N(\ell,x)=1$ in integers. If $\ell=0$ every nonzero term in (3) is at least $N$, so $\ell\ne0$. Each summand indexed by a prime in (6) then contributes strictly less than $N$. The integer $N x_p+\ell z_p$ is a multiple of $e_p$. If $e_p\ge2$, then $s_p e_p^2\ge p e_p=N$. If $e_p=1$, then $p=N$ and $z_p=N$, so a nonzero square would be at least $N^2$. Hence

$$
                     N x_p+\ell z_p=0\quad(p\in S).
$$

Every $x_p$ is nonzero, so the remaining terms in (6) force $a_p=N$ at every prime. Substituting the linear relations in (3) gives $Q_N(\ell,x)=\ell(c \ell+\sum_p s_p z_p x_p)$. Thus $\ell=\pm1$. Now $N\mid z_p$ is equivalent to $e_p\equiv1\bmod p$, and $a_p=N$ is the other condition in (4).

Conversely, under (4), $a_p=N$ and $N\mid z_p$ for all $p$, so $N\mid H$ and $d=N$. The integral change of variables $y_p=x_p+\ell z_p/N$ reduces (6) to

$$
                      Q_N=\ell^2+N\sum_{p\in S}s_p y_p^2 .
$$

This gives the two asserted vectors and no others. $\square$

## 6. Formal scope

The accompanying Lean 4 proofs cover (1) for every positive order, the criteria at orders one, two and three, and the equivalence of the universal order-two to order-three implication with both classical conjectures and with the absence of a squarefree composite satisfying (4). The quadratic-form proofs cover the equivalence with (4) and with each congruence, the necessary coordinate equations for every representation of one, and positivity on nonzero **integer** vectors. Coordinates away from the prime divisors are ignored. The real positive definiteness asserted here follows directly from (6). The universal implication itself remains unproved.

## References

1. G. Giuga, “Su una presumibile proprietà caratteristica dei numeri primi,” *Ist. Lombardo Sci. Lett. Rend. A* **83** (1950), 511–528.
2. T. Agoh, “On Giuga’s conjecture,” *Manuscripta Mathematica* **87** (1995), 501–510.
3. B. C. Kellner, [The equivalence of Giuga’s and Agoh’s conjectures](https://arxiv.org/abs/math/0409259), 2004.

---

Prepared with substantial AI assistance in the mathematics, writing, and internal checks. This preprint has not undergone independent human peer review. The [formal index](../lean/README.md) describes the scope of the Lean proofs.
