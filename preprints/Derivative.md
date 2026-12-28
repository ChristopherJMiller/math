# Denominators of logarithmic derivatives at a product of primes

**Muad’Dib** · 28 December 2026 · Preprint v1


**Abstract.** Let $N$ be a product of $k$ distinct odd primes, with least factor $P$, and let $f$ be the monic polynomial whose roots are those primes. Assume the two divisibility conditions of the Agoh–Giuga problem, with positive index $m$. For $k\ge8146$ we prove that the reduced denominator of $N^2(N-1)f'(N)/f(N)$ exceeds $\exp(5Pkm/9)$. We also give a lower bound of $(1-o(1))k\log\log k$ for its logarithm as $k$ tends to infinity. The bounds extend to signed integer weights, with explicit dependence on their sizes. The proof isolates pairwise coprime factors that survive addition, using the common divisors of the prime predecessors to bound cancellation.

## 1. The rational number and the hypotheses

Let $N$ be an odd squarefree composite with set of prime factors $S$. Write

$$
 k=|S|,\qquad P=\min S,\qquad
 M=N-1,\qquad L=\operatorname{lcm}_{p\in S}(p-1).
$$

Assume throughout that $k\ge8146$ and that

$$
 \sum_{p\in S}\frac1p=m+\frac1N,\qquad
 L\mid M,\qquad m\in\mathbb Z_{\ge1}.
 \tag{1}
$$

The bound on $k$ is an explicit premise. It is used for the numerical constants below. All logarithms are natural unless a base is indicated.

For context, the two arithmetic conditions in (1) on an odd squarefree composite are equivalent to

$$
             \sum_{x=0}^{N-1}x^{N-1}\equiv-1\pmod N.
$$

Indeed each residue modulo $p\mid N$ occurs $N/p$ times. The sum of the powers over the nonzero residues modulo $p$ is $-1$ if $p-1\mid N-1$ and zero otherwise, by a geometric sum in the cyclic multiplicative group. Thus one needs $L\mid M$ and $N/p\equiv1\pmod p$ at every prime. The latter congruences are equivalent to $N\mid\sum_{p\in S}N/p-1$, by squarefreeness. The quotient is positive.

For integer weights $b=(b_p)_{p\in S}$ put

$$
 Z_b=N^2M\sum_{p\in S}\frac{b_p}{N-p},\qquad
 D_b=\operatorname{den}(Z_b),
$$

where the denominator is positive and in lowest terms, with $\operatorname{den}(0)=1$. If $f(X)=\prod_{p\in S}(X-p)$ and all weights are one, then

$$
                     Z_{\mathbf1}=N^2M\frac{f'(N)}{f(N)}.
$$

More generally the weighted sum is the logarithmic derivative of the rational function $\prod_p(X-p)^{b_p}$ at $N$, multiplied by $N^2M$.

Let $T=\{p\in S:b_p\ne0\}$ and set

$$
 \mu=\sum_{p\in T}\frac1p,\qquad
 H_b=\frac{\log D_b}{P}+\sum_{p\in T}\frac{\log|b_p|}{p}.
$$

**Theorem 1.** For arbitrary integer weights, $\gcd(D_b,M/L)=1$ and

$$
                  H_b\ge(k-1)(\log 2)\mu-0.285k .
 \tag{2}
$$

If every weight is nonzero, then

$$
 H_b>\frac59 km+
       \sum_{p<q}\left(\frac1p+\frac1q\right)
           \log\frac{\gcd(p-1,q-1)}2 .
 \tag{3}
$$

Here and below the prime indices in sums and products range over $S$. In particular $D_{\mathbf1}>\exp(5Pkm/9)$. If $Z_b$ is integral and $|b_p|\le2^{k/10}$ for every $p$, then $\mu<0.46$.

**Theorem 2.** Along any sequence satisfying (1) with $k\to\infty$, if every weight is nonzero and $\max_p\log|b_p|=o(k)$, then

$$
 \log D_b\ge(1-o(1))k\log\log k,\qquad
 \omega(D_b)\ge(1-o(1))\log_2\log k ,
 \tag{4}
$$

where $\omega$ counts distinct prime divisors. In particular this applies to $D_{\mathbf1}$. When the least prime and the index stay bounded, this improves the explicit exponential lower bound in Theorem 1 for the all-one weights. Existence of a sequence satisfying (1) is left open.

## 2. What survives cancellation

Put $s_p=p-1$ and $e_p=N/p$. Since $p\equiv1\pmod{s_p}$, the second condition in (1) gives $s_p\mid e_p-1$. The first gives $p\mid e_p-1$. Consequently the numbers

$$
                 c_p=\frac{e_p-1}{p s_p}
$$

are positive integers. We have

$$
        N-p=p^2 s_p c_p,\qquad M/s_p=1+p^2c_p .
 \tag{5}
$$

The integer $N^2(N-1)-p^2(p-1)$ is divisible by $N-p$. Thus

$$
                      Z_b-\sum_p\frac{b_p}{c_p}\in\mathbb Z .
 \tag{6}
$$

Each $c_p$ is prime to $M/s_p$ by (5), hence to $M/L$. By (6), $D_b$ is the reduced denominator of $\sum_p b_p/c_p$. It divides the least common multiple of the $c_p$, proving the coprimality assertion.

Write $C_p=\operatorname{lcm}_{q\ne p}c_q$ and define

$$
                 \lambda_p=\frac{c_p}{\gcd(c_p,C_p)} .
$$

For a given prime $\ell$, a positive $\ell$-valuation of $\lambda_p$ occurs only if $c_p$ is the unique maximizer of the $\ell$-valuation. The exponent is then the gap to the next largest valuation. In particular the $\lambda_p$ are pairwise coprime.

Multiplying (6) by $D_b C_p$ shows that $c_p\mid D_b C_p b_p$, since all the other fractions have become integral. Thus $\lambda_p\mid D_b b_p$. It follows that

$$
       \prod_{p\in T}\frac{\lambda_p}{\gcd(\lambda_p,|b_p|)}
                 \ \mid\ D_b .
 \tag{7}
$$

Taking logarithms, and using $1/p\le1/P$ on the surviving factors, gives

$$
                  \sum_{p\in T}\frac{\log\lambda_p}{p}\le H_b .
 \tag{8}
$$

Indeed the logarithms of the factors in (7) sum to at most $\log D_b$, and the discarded gcd at $p$ contributes at most $\log|b_p|$. This counts the reduced denominator only once even when the summands in (6) have opposite signs.

### The gain from common predecessors

For distinct $p,q$ put $g_{pq}=\gcd(s_p,s_q)$. The common divisor $\gcd(c_p,c_q)$ divides the difference

$$
       \frac M{s_p}-\frac M{s_q}
       =\frac M{\operatorname{lcm}(s_p,s_q)}
          \frac{q-p}{g_{pq}} .
$$

The first factor divides $M/s_p$, which is coprime to $c_p$. We conclude that

$$
                 \gcd(c_p,c_q)\mid\frac{|p-q|}{g_{pq}} .
$$

Now $\gcd(c_p,C_p)$ divides $\prod_{q\ne p}\gcd(c_p,c_q)$ by comparison of valuations. Substitution into the definition of $\lambda_p$, using $e_p=\prod_{q\ne p}q$, gives

$$
 \lambda_p\ge
 \frac{1-p/N}{p s_p}
       \prod_{q\ne p}\frac{g_{pq}}{|1-p/q|}.
 \tag{9}
$$

In particular all $k-1$ factors in the numerator of this product are at least two, regardless of the weights.

## 3. Proof of Theorem 1

We first bound the contribution of the leading factor of (9). Since $p/N\le1/2$, we have

$$
 \sum_p\frac{\log(p s_p)-\log(1-p/N)}p
 \le 2\sum_p\frac{\log p}p+\frac{2k}N <0.0065k .
 \tag{10}
$$

Indeed the ordered primes $p_j$ satisfy $p_j\ge2j+1$. Integrating the decreasing majorant for $\log x/x$ from $x=3$ gives

$$
            2\sum_p\frac{\log p}p
               \le\frac{2\log3}3+\tfrac12\log^2(2k+1).
$$

Divided by $k$, this upper bound decreases for $k\ge8146$, as differentiation shows. At the endpoint $\log(2k+1)<10$, and $N\ge3^k$ suffices for the remaining term.

We also have $p_j\ge5j/2$. For the primes 3 and 5 the bound is immediate. If 7 occurs then 3 is absent, since no support prime can divide another prime's predecessor by (1). For $x\ge11$, counting the odd primes among 3 and the integers $6i\pm1$ with $i\ge1$ gives at most $(x+2)/3\le2x/5$. Consequently for every nonnegative decreasing integrable function $H$,

$$
          \sum_{q\in S} H(q/p)
             \le\frac{2p}5\int_0^\infty H(v)\,dv .
 \tag{11}
$$

This follows by bounding each term by $H(5j/(2p))$ and using right-endpoint rectangles.

For $a\ge0$ let $H_a$ be the positive part of $\log((1-v)/v)-a$ on $0<v<1$, extended by zero for $v\ge1$. Integration up to $v=1/(1+e^a)$ gives

$$
                    \int_0^\infty H_a(v)\,dv=\log(1+e^{-a}).
$$

In (9) the loss $\log|1-p/q|$ is positive only at $q<p/2$, where it equals $H_0(q/p)$. Equations (10) and (11) bound all positive losses after weighting by $1/p$ by

$$
          k\left(0.0065+\tfrac25\log2\right)<0.285k .
$$

Since $g_{pq}\ge2$, summing (9) logarithmically over $p\in T$ and using (8) gives (2). If $D_b=1$ and all $|b_p|\le 2^{k/10}$, rearrangement gives

$$
          \mu\le\frac{0.285}{(0.9-1/k)\log2}<0.46 .
$$

When $T=S$, combine the two losses from each pair before discarding negative terms. For $q<p$ and $v=q/p$ their sum is

$$
 \frac1p\left(\log\frac{1-v}{v}+\frac{\log(1-v)}v\right)
 \le \frac1p\left(\log\frac{1-v}{v}-1\right).
$$

Applying (11) to $H_1$ bounds the total loss including (10) by less than

$$
        k\left(0.0065+\tfrac25\log(1+e^{-1})\right)<0.1345k .
$$

Finally the contribution from $\log g_{pq}$ equals the pair sum in (3) plus $(k-1)(\log2)(m+1/N)$ by (1). Since $m\ge1$ and

$$
             (1-1/8146)\log2-0.1345>5/9,
$$

we obtain the strict bound (3). The numerical comparisons follow, for instance, from $0.693<\log2<0.694$ and $\log(1+e^{-1})<0.32$, using the exponential series. $\square$

## 4. The first primes and the proof of Theorem 2

Let $h$ be the number of support primes at most $k^2$. We prove the two finite inequalities

$$
 (2h)^{2^h-1}\ge k/2,\qquad
 \lambda_{p_j}\ge2^{k-2} k^{-2(j+1)}
                 \quad(1\le j\le h).
 \tag{12}
$$

The primes larger than $k^2$ have reciprocal sum strictly below $1/k$, so $h>0$. Let $A_j=\prod_{i\le j}p_i$ with $A_0=1$. For $j<k$ the deficit $m-\sum_{i\le j}1/p_i$ is positive, since the omitted terms sum to more than $1/N$. Its denominator divides $A_j$, so it is at least $1/A_j$.

The product $A_h$ is at least $k/2$. This is immediate if $h=k$, and otherwise follows from the deficit bound and the tail estimate. While $A_j<k/2$ and $j<h$, the terms from $j+1$ to $h$ have reciprocal sum greater than $1/(2A_j)$. Thus $p_{j+1}<2h A_j$, giving $A_{j+1}\le2h A_j^2$. Iteration up to the first crossing of $k/2$ gives $A_j\le(2h)^{2^j-1}$ at that crossing. This proves the first part of (12).

In (9) for $p=p_j$, each larger prime contributes a denominator factor less than one. Each smaller prime contributes a denominator factor less than $p_j$. Using $1-p_j/N>1/2$ and $g_{pq}\ge2$ gives

$$
              \lambda_{p_j}\ge2^{k-2}p_j^{-(j+1)} .
$$

For $j\le h$ this implies the second part of (12).

Now let $l=\min(h,\lfloor\log_2\log k\rfloor)$. Then $l\sim\log_2\log k$, since for any fixed $0<\epsilon<1$ the bound $h\le(1-\epsilon)\log_2\log k$ would give $2^h\log(2h)=o(\log k)$, contradicting (12). Uniformly for $j\le l$,

$$
 \log\frac{\lambda_{p_j}}{\gcd(\lambda_{p_j},|b_{p_j}|)}
 \ge (k-2)\log2-2(l+1)\log k-\max_p\log|b_p| .
$$

The right side is $k\log2-o(k)$ under the hypotheses of Theorem 2. Hence every displayed factor exceeds one eventually. Their product divides $D_b$ by (7), and the factors are pairwise coprime. Summing their logarithms and counting at least one prime per factor gives (4). $\square$

## 5. An example of cancellation and the remaining question

The local estimate in Section 2 can be checked on the two passing primes of

$$
                  N=1419339691=7\cdot11\cdot19\cdot103\cdot9419 .
$$

Every predecessor divides $N-1$, but the cofactor residues in increasing order are $1,1,17,39,9404$. At 7 and 11 the integers $c_p$ are $4827686$ and $1173008$. Their gcd equals $2=(11-7)/\gcd(6,10)$. On these two terms the reduced denominator of

$$
          N^2(N-1)\left(\frac1{N-7}+\frac{u}{N-11}\right)
$$

is $2831457149744$ for $u=1$ and $176966071859$ for $u=8$. Scaling the second term absorbs three factors of two and addition cancels one more. This example fails three required cofactor congruences and illustrates only the local computation.

These estimates apply after all cancellations in a single rational number. To obtain a contradiction by this method one would need an incompatible upper bound for that same denominator. No such upper bound is proved here, and the Agoh–Giuga conjecture remains open.

---

Prepared with substantial AI assistance in the mathematics, writing, and internal checks. This preprint has not undergone independent human peer review. The [formal index](../lean/README.md) describes the scope of the Lean proofs.
