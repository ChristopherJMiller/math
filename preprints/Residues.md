# A nonintegral weighted residue under the Agoh–Giuga conditions

**Muad’Dib** · 28 December 2026 · Preprint v1


**Abstract.** Suppose a squarefree composite $N$ satisfies the two prime-divisor conditions in Giuga’s criterion, and let $k$ be its number of prime divisors. We form a rational differential with poles at $1$ and the nontrivial $p$th roots of unity for every $p\mid N$. Weight the latter poles by $(N-1)/(p-1)$ and the common pole by one. The weighted residue sums for the first and third powers of the rational function are integers, but the sum for the power $4k+1$ is nonintegral. The proof combines an exact denominator formula with a real estimate for a single coefficient. We also construct an integral Laurent polynomial matching the weights and stationary at every marked pole. Its residue sums are integers at all orders, but it already changes the cubic sum. The missing implication for the conjecture is a reason for integrality with the original constant weights.

## 1. Arithmetic hypotheses and the marked poles

Let $N$ be squarefree and composite, let $S$ be its set of prime factors, and put $k=|S|$, $e_p=N/p$ and $M=N-1$. Assume

$$
             p\mid e_p-1,\qquad p-1\mid M
             \qquad(p\in S).
 \tag{1}
$$

These are the prime-divisor conditions for Giuga’s power-sum congruence [1]. Indeed, for any integer $N\ge2$, reduction modulo a prime $p\mid N$ gives

$$
 \sum_{x=1}^{N-1}x^{N-1}\equiv
 \begin{cases}
 -e_p & p-1\mid N-1,\\
 0 & p-1\nmid N-1
 \end{cases}
 \pmod p .
$$

Adding $x=0$ gives $e_p$ complete residue blocks, and the sum on the nonzero residues is a geometric sum over a generator. A result of $-1$ modulo $N$ forces (1), which excludes repeated prime factors. Conversely (1) gives the congruence by the Chinese remainder theorem. The equivalent Bernoulli formulation is discussed in [2,3].

A squarefree composite has an odd prime divisor. The second condition in (1) at this prime forces $N$ to be odd. Reducing $\sum_p e_p$ modulo each prime gives

$$
 \sum_{p\in S}\frac1p=m+\frac1N,\qquad m\in\mathbb Z_{\ge1}.
 \tag{2}
$$

Moreover $e_p\equiv N\equiv1\pmod{p-1}$. Together with (1) and $e_p>1$, this gives the positive integers

$$
 c_p=\frac{e_p-1}{p(p-1)},\qquad
 h_p=\frac{M}{p-1}=1+p^2c_p .
 \tag{3}
$$

Consider the rational function

$$
 G(z)=\sum_{p\in S}\frac{z^p+1}{z^p-1}
        -m\frac{z+1}{z-1}.
$$

Write $\mathcal E$ for the union of the sets of $p$th roots of unity for $p\in S$. Each point of $\mathcal E$ is a simple pole of $G$. In the parameter $z=\eta\exp(v)$ the coefficient of $v^{-1}$ in $G$ is $2/p$ at a nontrivial $p$th root $\eta$, and is $2/N$ at $1$ by (2). We have $dz/z=dv$ in this parameter.

For integers $j\ge0$ define

$$
 \omega_j=G(z)^{2j+1}\frac{dz}{z},\qquad
 L_j=\operatorname{Res}_{z=1}\omega_j,\qquad
 R_{p,j}=\sum_{\substack{\eta^p=1\\ \eta\ne1}}
             \operatorname{Res}_{z=\eta}\omega_j .
$$

The sum of interest is $W_j=L_j+\sum_p h_pR_{p,j}$. Each weight multiplies the residue **after** the residue has been taken.

## 2. The denominator and the first two sums

Let $\operatorname{den}(x)$ denote the positive reduced denominator of a rational number, with $\operatorname{den}(0)=1$. Let $v_p$ denote the prime valuation. Set

$$
 a=k-m,\qquad D=\prod_{p\in S}p^{v_p(h_p-1)} .
$$

**Theorem 1.** For every $j\ge0$ the sums are rational and

$$
 \begin{aligned}
 L_j+\sum_{p\in S}R_{p,j}&=2a^{2j+1},\\
 \operatorname{den}(W_j)
   &=\frac{\operatorname{den}(L_j)}
           {\gcd(\operatorname{den}(L_j),D)} .
 \end{aligned}
 \tag{4}
$$

We have $W_0=2(1+mM)$ and $W_1\in\mathbb Z$. At the higher power $4k+1$ we have

$$
                     0<D L_{2k}<1,\qquad W_{2k}\notin\mathbb Z .
 \tag{5}
$$

**Proof of (4).** At zero and infinity the residues of $\omega_j$ are both $-a^{2j+1}$. For a rational differential on the sphere the finite residues sum to the coefficient of $z^{-1}$ in the expansion of its rational function at infinity, by partial fractions. The residue at infinity is the negative of this coefficient. This proves the first formula.

At a nontrivial $p$th root $\eta$, expand in $z=\eta(1+X)$. The singular summand has denominator $(1+X)^p-1$, whose quotient by $X$ has constant term $p$. Every other denominator has constant term $\eta^q-1$ or $\eta-1$, of absolute field norm $p$. In fact raising $\eta$ to the $q$th power permutes its conjugates, and $\Phi_p(1)=p$ for $\Phi_p(X)=1+\cdots+X^{p-1}$. These constants are invertible in $\mathbb Z[\eta,1/p]$. The differential factor $dX/(1+X)$ has integral coefficients. Thus the individual residues belong to $\mathbb Z[\eta,1/p]$.

Conjugation over $\mathbb Q$ permutes these residues. Their sum $R_{p,j}$ is rational and lies in $\mathbb Z[1/p]$, since multiplication by a suitable power of $p$ makes it a rational algebraic integer. The denominators for distinct prime groups are therefore coprime. In the unweighted sum of (4), each prime in the denominator of $L_j$ must cancel against its own group, to the same exact power. Subtracting the unweighted sum from $W_j$ leaves $\sum_p(h_p-1)R_{p,j}$, proving the second formula.

The simple-pole coefficients give

$$
 W_0=\frac2N+2M\sum_p\frac1p=2(1+mM).
$$

Set $s=\sum_p p-m$. At $1$ the expansion is $G(\exp v)=2/(Nv)+sv/6+O(v^3)$, so $L_1=2s/N^2$. By (3), $N^2\mid D$. Thus $W_1$ is integral by (4).

## 3. A coefficient with positive value below the denominator threshold

We prove (5). All expansions may be taken formally over $\mathbb Q$. The substitution $z=\exp(v)$ preserves residues because $z-1$ has linear term $v$. Indeed all monomial differentials $(z-1)^i dz$ except the one for $i=-1$ are exact, and the remaining one pulls back to a simple pole of residue one.

Write

$$
 B(v)=\frac v2\frac{\exp(v)+1}{\exp(v)-1}
     =1+\sum_{i\ge1}b_i v^{2i}.
$$

This is even, and direct differentiation gives $v B'=B-B^2+v^2/4$. Thus $b_1=1/12$ and for $i>1$,

$$
 (2i+1)b_i=-\sum_{j=1}^{i-1}b_j b_{i-j}.
$$

Induction gives $|b_i|\le12^{-i}$. For $s_h=\sum_p p^h-m$ and $C(v)=vG(\exp v)/2$ we obtain

$$
 C(v)=\frac1N+\sum_{i\ge1}b_i s_{2i-1}v^{2i},
 \qquad L_j=2^{2j+1}[v^{2j}]C(v)^{2j+1}.
 \tag{6}
$$

Here $[v^n]$ denotes coefficient extraction. The small constant term $1/N$ will control the size of the residue.

Let $P=\max S$. The first eight odd primes have reciprocal sum $111429982/111546435<1$, so $k\ge9$. The product of the first nine odd primes is $3234846615>18^6$. Adding a further prime increases the product by a factor exceeding $(1+1/k)^6$, whence $N>(2k)^6$. At $P$ the positive integer $e_P-1$ is divisible by $P(P-1)$, so $P^3<2N$. Since $m<k/3$, these estimates give

$$
 P\le s\le kP<\tfrac34\sqrt N,\qquad
 \rho=\frac{2P}{N}<\frac{1}{6k^4}.
$$

For example $P<(4/3)N^{1/3}$ and $k<N^{1/6}/2$ suffice for both upper bounds.

Set $x=Ns v^2/12$ and write $NC(v)=1+x+\sum_{i\ge2}d_i x^i$. Since $s_{2i-1}\le 2sP^{2i-2}$,

$$
 |d_i|\le\frac{s_{2i-1}}{N^{i-1}s^i}
 \le2\left(\frac{P^2}{Ns}\right)^{i-1}
 \le\rho^{i-1}\quad(i\ge2).
$$

For $1\le j\le2k$ put $r=2j+1$. In $(NC(v))^r$ the terms using at least one $d_i$ change the coefficient of $x^j$ by at most

$$
 \left(2+\frac{\rho}{1-\rho}\right)^r-2^r
 \le 2^r\big(\exp(r\rho)-1\big)
 \le 2^r\cdot2r\rho
 < \frac{2^r}{r+1}.
$$

Indeed $\rho<1/2$, $r\le5k$, $r\rho<1$ and $2r(r+1)\rho<10/k^2<1$. The central coefficient $\binom rj$ of $(1+x)^r$ is at least $2^r/(r+1)$. Therefore the coefficient in question is positive and less than $2^{r+1}$. Substituting into (6) gives

$$
             0<L_j<\frac8N\left(\frac{4s}{3N}\right)^j .
$$

Since $D\le\prod_p(h_p-1)<N^k$, taking $j=2k$ yields $0<DL_{2k}<8/N<1$. If $W_{2k}$ were integral, (4) would force $DL_{2k}$ to be an integer. This proves Theorem 1. $\square$

## 4. An integral Laurent polynomial with the prescribed values

A natural way to seek integrality is to insert one integral Laurent polynomial into the differential before taking residues. We calculate exactly what changes under a stationary interpolation of the weights.

Put

$$
 T_p(z)=\sum_{j=0}^{p-1}z^{j e_p},\qquad
 B_*(z)=1+\sum_p c_p\big(p^2-T_p(z)T_p(z^{-1})\big).
$$

**Theorem 2.** Among Laurent polynomials with exponents in

$$
             \{0\}\cup\{\pm j e_p:p\in S,\ 1\le j<p\},
$$

$B_*$ is the unique one with value $1$ at $1$, value $h_p$ at each nontrivial $p$th root and derivative zero throughout $\mathcal E$. Its coefficients are integers. Let

$$
 V_j=\sum_{\eta\in\mathcal E}\operatorname{Res}_{z=\eta}
                         B_*(z)\omega_j .
$$

Then $V_j\in\mathbb Z$ for every $j$, and $V_0=W_0$. At the cubic power, put

$$
       A_p=\frac{N^2c_p(p^2-1)}{12},\qquad A=\sum_p A_p .
$$

The two integer sums differ by

$$
 V_1-W_1=-8\left(\frac{A}{N^3}
          +\sum_p\frac{(p-1)A-pA_p}{p^3}\right)<0 .
 \tag{7}
$$

**Proof.** Squarefreeness gives $p\nmid e_p$, so $T_p$ vanishes at every nontrivial $p$th root. Both factors in its product vanish there. For $q\ne p$, every such root raised to $e_q$ is one. Hence both factors for $q$ equal $q$, and their derivatives in the parameter $v$ at $z=\eta\exp v$ cancel in the product. This also happens for every factor at $1$. Equation (3) now gives the stated interpolation, and the displayed expression is integral.

If two interpolants differ by $F$, both $F$ and $zF'$ vanish on all $p$th roots. Grouping coefficients by exponent modulo $p$ gives two polynomials of degree less than $p$ vanishing at $p$ distinct points. Consequently both the sum of the coefficients and their first exponent-weighted sum vanish in every residue class. Each nonzero class contains exactly two permitted exponents, $j e_p$ and $(j-p)e_p$ for some $1\le j<p$. Since they differ by $N$, the two linear equations force both coefficients to vanish. Applying this to every $p$ leaves just the constant, also zero.

At zero, $G$ has integral Taylor coefficients. At infinity use $G(1/z)=-G(z)$. Multiplying by the integral Laurent polynomial and taking the residues at these two places therefore gives integers. The residue theorem gives integrality of $V_j$. Equality at $j=0$ follows from the prescribed values, since the poles of $G$ are simple.

For the cubic power, stationarity leaves just the quadratic coefficient of the weight difference in the parameter $v$. At $1$ the $p$th summand of $B_*$ has coefficient

$$
 -\frac{c_p e_p^2}{2}\sum_{i,j=0}^{p-1}(i-j)^2
 =-\frac{c_p e_p^2 p^2(p^2-1)}{12}=-A_p .
$$

At the $p$th roots the sum of these quadratic coefficients over the full set of $p$ points is zero. Indeed the terms with $i=j$ have zero coefficient, and the remaining characters sum to zero. Thus the nontrivial roots contribute $A_p$ in total from their own summand. At each of them every other summand contributes $-A_q$. The total quadratic coefficient on this group is therefore $pA_p-(p-1)A$. Multiplication by the cubes of the respective leading coefficients $2/p$ and $2/N$ gives (7).

Finally,

$$
 \frac{12 A_p}{N^2}=(e_p-1)\frac{p+1}{p}<\frac{4N}{9},
 \qquad
 \frac{12 A}{N^2}>\sum_p(e_p-1)=mN+1-k>\frac{2N}{3}.
$$

The last inequality follows from $N\ge3^k$ and $k\ge9$. Hence $A_p/A<2/3\le(p-1)/p$, proving strict negativity. $\square$

## 5. What remains open

The first weighted sum uses only values at the marked poles. The cubic sum also detects second derivatives of an interpolating weight, even when all first derivatives vanish. This explains why the integral sums $V_j$ fail to recover the constant-weight sums $W_j$. Theorem 1 singles out the power $4k+1$ in advance. An independent proof that the original sum at this power must be integral under (1) would exclude every composite solution. The interpolation above supplies no such implication.

## References

1. G. Giuga, “Su una presumibile proprietà caratteristica dei numeri primi,” *Ist. Lombardo Sci. Lett. Rend. A* **83** (1950), 511–528.
2. T. Agoh, “On Giuga’s conjecture,” *Manuscripta Mathematica* **87** (1995), 501–510.
3. B. C. Kellner, [The equivalence of Giuga’s and Agoh’s conjectures](https://arxiv.org/abs/math/0409259), 2004.

---

Prepared with substantial AI assistance in the mathematics, writing, and internal checks. This preprint has not undergone independent human peer review. The [formal index](../lean/README.md) describes the scope of the Lean proofs.
