#let ink = rgb("#172938")
#let muted = rgb("#516171")
#let green = rgb("#30465c")
#let sienna = rgb("#924922")
#let mist = rgb("#f3f5f7")
#let caps(body, hue:green) = text(font:"Helvetica Neue",weight:"bold",size:8.3pt,tracking:0.85pt,fill:hue,body)
#let heads(t) = block(above:13pt,below:6pt,sticky:true)[#text(font:"Helvetica Neue", weight:"bold", fill:green,size:13.3pt,t)]
#let title(t) = block(above:5pt,below:9pt)[#text(size:24pt,weight:"bold",tracking:-0.3pt,hyphenate:false,t)]
#let callout(body) = block(width:100%,fill:mist,inset:(x:13pt,y:10pt),stroke:(left:2pt+green),above:9pt,below:10pt,body)
#let proofnote(titletext, topic, status, body) = {
 set document(title:titletext, date: none)
 set page(paper:"us-letter", margin:(x:0.96in,top:0.94in,bottom:0.94in),
   header:[#caps[NUMBER THEORY   /   AGOH–GIUGA] #h(1fr) #caps(topic,hue:muted)],
   footer:[#line(length:100%,stroke:0.5pt+green)
      #text(size:8pt,fill:muted)[Generated primarily by Claude and ChatGPT #h(1fr) 28 Dec 2026 #h(1fr) #status #h(1fr) #context counter(page).display("1 / 1",both:true)]])
 set text(font:"Libertinus Serif",size:12.05pt,lang:"en",fill:ink)
 set par(leading:0.635em,justify:true)
 set block(spacing:0.8em)
 show link: set text(fill:green)
 show math.equation.where(block:true):set block(above:8pt,below:8pt)
 show heading.where(level:1):it=>heads(it.body)
 body
}
#let tablebase=table.with(stroke:(i,j)=>(bottom:0.35pt+rgb("#c5d3d2")),inset:(x:6pt,y:5pt),fill:(_,j)=>if j==0 {mist})

#show: proofnote.with("A common-divisor bound for two Agoh–Giuga congruences","DIOPHANTINE APPROXIMATION","Preprint")
#set text(size:11.65pt)
#title[A common-divisor bound for two\ Agoh–Giuga congruences]

#caps[ABSTRACT]
For two prime factors $p<q$ of a hypothetical composite solution $N$, the quotient $t=(N/q-1)/(q(q-1))$ is a positive integer. For fixed $t$, $p$ is at most $q^(3/4+o(1))$. The bound strengthens as the relative size of $gcd(p-1,q-1)$ moves away from one third on a logarithmic scale. The argument gives a uniform error estimate for two polynomial divisibilities over the integers. The proof combines auxiliary polynomials with a comparison of root sums over zero and one. A polynomial family attains one endpoint of the resulting inequality.

= 1. The theorem
All logarithms are natural. Define the polynomials
$ R(X,Y) = 1+t(Y-1)(X+Y), quad H(Y)=(Y-1)(1+t Y^2). $
#callout[
*Theorem.* Let $2<=p<q$ and $t>=1$ be integers satisfying
$ p^2 divides R(p,q), quad p-1 divides H(q). quad "(1)" $
Set $g=gcd(p-1,q-1)$, $s=(log g)/(log p)$ and
$ B(s) = 1+s^2+ (1-s)^2/2 = 4/3+3/2 (s-1/3)^2. $
For an absolute constant $C$ one has
$ log q >= B(s) log p - C (log p)^(6/7)(log(2t))^(1/7). quad "(2)" $
]
There is no primality assumption in this statement. The estimate is most useful for $log(2t)=o(log p)$. In that range a sequence with $(log q)/(log p) -> 4/3$ must have $g=p^(1/3+o(1))$. At the opposite extreme $g=p^(1+o(1))$ requires $q>=p^(2-o(1))$. Section 7 gives an example attaining the latter growth rate.

Since $B(s)>=4/3$, (2) also gives, for $0<epsilon<=1/4$,
$ p <= (2t)^(C_1 epsilon^(-6)) q^(3/4+epsilon) quad "(3)" $
with an absolute $C_1$. This follows from the optimization step. It remains open whether the exponent $3/4$ is optimal.

*Proof idea.* The common divisor separates the conditions over $X=1$ into two constraints whose multiplicities can be chosen independently. The three resulting orders yield the quadratic $B(s)$. Interpolation forces an auxiliary equation. To deal with its possible curve components, compare the sum of the complex roots over $X=0$ and $X=1$.
#pagebreak()
= 2. Application and comparison
A composite solution of Giuga's congruence would satisfy
$ sum_(a=1)^(N-1) a^(N-1) equiv -1 mod N. $
For any prime divisor $v$ of $N$, adding the term $a=N$ and summing over blocks of $v$ consecutive terms gives zero modulo $v$ unless $v-1 divides N-1$. Otherwise the sum equals $-N/v$ modulo $v$ by cyclicity of the nonzero residues. Thus $N/v equiv 1 mod v$. Since $v-1$ also divides $N/v-1$, $v(v-1) divides N/v-1$.

Choose any two prime divisors $p<q$, write $N=M p q$, and put $t=(M p-1)/(q(q-1))$. The argument uses only
$ p(p-1) divides M q-1, quad q(q-1) divides M p-1. quad "(4)" $
Indeed, $gcd(p,q)=1$ follows from $p divides M q-1$. Thus $R(p,q)=p(M+t(q-1))$. Multiplying the parenthesis by $q$ gives $M q+M p-1$, divisible by $p$. Also $H(q)=p M q-1$. This proves (1). Conversely, given (1), the integer $M=(1+t q(q-1))/p$ is positive. The same two identities give (4) by reducing modulo $p$ and $p-1$.

*Corollary.* If $N$ tends to infinity through triples satisfying (4) with $t=N^(o(1))$, then $p q<= N^(7/12+o(1))$. In fact $N=q+t q^2(q-1)>=t q^3/2$. Apply (3) with fixed $epsilon$, take a limit superior and then let $epsilon$ decrease to zero. This corollary does not force the presence of any pair with such a small quotient.

*An elementary baseline.* The integer $D=R(p,q)/p^2$ satisfies $2t<D<=2t(q/p)^2$, using $q>=p+1$. Reducing modulo $p-1$ gives $D equiv 1+t(q^2-1)$ and
$ (D-1)(D+t) equiv t(q+1) H(q) equiv 0 mod (p-1). $
Thus $p<=1+(D-1)(D+t)$, and $p=O(t^(2/5) q^(4/5))$. For fixed $t$, (3) improves this exponent.

*Related questions.* Grau and Sánchez Galán #link("https://arxiv.org/pdf/2612.08266v1#page=28")[\[1, §S6.1\]] give a divisor test for two-prime completions of a prescribed cofactor at index one. Yu #link("https://doi.org/10.5281/zenodo.24803880")[\[2\]] treats fixed additive patterns of prime divisors. Here $M$ and the gap $q-p$ may both vary. In fact, when $q-p$ is fixed and $p$ grows, (3) requires $t$ to grow as a positive power of $p$. The second auxiliary polynomial in Section 5 follows the principle of Runge's method for integral points #link("https://doi.org/10.4064/aa-62-2-157-172")[\[3\]]. All estimates needed here are proved below.

The derivation of (4) uses only the local conditions at the two selected divisors. The example at the end shows that even a pair of primes satisfying (4) can leave a cofactor that fails a required congruence.
#pagebreak()
= 3. Quantitative setup
Write $T=2t$. A finite list of rational numbers has *cost* at most $D$ if it can be written over one positive integer denominator with the denominator and all absolute numerators at most $T^D$. For polynomials this applies to the coefficient list. All constants are absolute. Two elementary facts suffice.

*Small integer solutions.* For $a$ homogeneous integer equations on $n>a$ variables with coefficient moduli at most $H_0>=1$, there is a nonzero integer solution of maximum coordinate modulus at most
$ 2(3n H_0)^(a/(n-a)). $
To see this, take the least integer $b>(3n H_0)^(a/(n-a))$. The $(b+1)^n$ vectors with coordinates in $[0,b]$ have at most $(3n H_0 b)^a$ images. Take the difference of two with the same image.

*Coefficient bounds.* An integral polynomial of degree at most $200r$ in two variables, with integer coefficients bounded by $T^(O(r^2))$, has primitive integral irreducible factors with the same bound. Indeed substitute $X=Z$, $Y=Z^(200r+1)$. This preserves individual coefficients, since no factor has larger $X$-degree than the product. The resulting univariate product $U$ has degree $O(r^2)$. For each integral factor $V$ with integral quotient,
$ norm(V)_1 <= 2^(deg V) cal(M)(V) <= 2^(deg U) cal(M)(U) <= 2^(deg U) norm(U)_1. $
Here $norm(dot)_1$ sums absolute coefficients and $cal(M)$ is the modulus of the leading coefficient times the product over roots of the larger of one and their modulus. The first two inequalities follow by expansion and multiplicativity. For the last, average $log abs(U)$ on circles of radii decreasing to one and avoiding its roots. The mean of $log abs(z-alpha)$ on $abs(z)=R_0 != abs(alpha)$ is $log max(R_0,abs(alpha))$, by expanding the logarithm of the smaller term divided by the larger. Gauss's lemma extends this estimate to the bivariate factors.

*Reduction of the problem.* For each integer $r>=10$ put $beta=B(s)-1/r$. The alternatives are
$ q>p^beta quad "or" quad log p<= C_2 r^6 log T quad "(5)" $
with an absolute constant $C_2$. Thus assume $q<=p^beta$. Put $u=(p-1)/g$. Since $gcd(u,(q-1)/g)=1$, (1) yields
$ g divides q-1, quad u divides 1+t q^2. $
This splitting controls the dependence of the bound on $s$.
#pagebreak()
= 4. Interpolation at three conditions
Let $L=100r$, $b=floor(L s)$, $c=floor(L(1-s)/2)$ and $V=L B(s)-2$. Seek a nonzero integral polynomial $F$ with monomials
$ X^i Y^j, quad i,j>=0, quad i+beta j<V. $
Impose the following vanishing conditions over $QQ$.

+ Expand in $X^i R^j Y^h$ with $h=0,1$. Require zero coefficients for $i+2j<L$.
+ Expand in $(X-1)^i (Y-1)^j$. Require zero coefficients for $i+j<b$.
+ Expand in $(X-1)^i (1+t Y^2)^j Y^h$ with $h=0,1$. Require zero coefficients for $i+j<c$.

These are bases by polynomial division in $Y$. The equation count is at most
$ L^2/2+L + b(b+1)/2+c(c+1) <= L^2 B(s)/2 + 2L. $
There are at least $V^2/(2 beta)$ monomials, by covering the open triangle with the unit squares based at its lattice points. This exceeds the displayed bound by at least $L$, using $B(s)>=4/3$, $r>=10$ and $L=100r$.

The matrices have cost $O(r)$. In the first expansion replace
$ Y^2= R/t-(X-1)Y+X-1/t. $
Each step lowers the unexpanded degree in $Y$, with bounded branching and at most one new denominator $t$. The other expansions use $Y^2=((1+t Y^2)-1)/t$ in their new basis or binomial sums. Clearing a common power of $t$ costs $O(r)$. The number of unknowns is $O(r^2)$. Section 3 gives a solution of cost $O(r^2)$, including an integral scaling to clear the first expansion.

Write $z_+=max(z,0)$. In the expansion of $F$ in powers of $X-1$, the coefficient of order $i$ is divisible over $QQ[Y]$ by $(Y-1)^((b-i)_+) (1+t Y^2)^((c-i)_+)$ because the two factors are coprime. This product is primitive, so divisibility holds over $ZZ[Y]$. Since $p-1=g u$, each evaluated term is divisible by $g^b u^c$ even if $g,u$ share factors. The first expansion also gives divisibility by $p^L$. Thus
$ p^L g^b u^c divides F(p,q), quad p^L g^b u^c >= 2^(-c) p^(L B(s)-1). $
Rounding the two orders down loses at most $s+(1-s)=1$ in the exponent. The absolute value of $F(p,q)$ is at most $T^(O(r^2))p^V$. Hence $log p=O(r^2 log T)$ or $F(p,q)=0$.
#pagebreak()
= 5. A second polynomial
If $F(p,q)=0$, choose a primitive integral irreducible factor $f$ through $(p,q)$. It has degree at most $200r$ and cost $O(r^2)$. If $f$ is a polynomial in $X$ alone, apply the elementary univariate root bound. Otherwise write $m=deg_Y f>=1$.

The following observation applies twice. If an integral polynomial $G$, nonzero modulo $f$, vanishes at $(p,q)$, then $"Res"_Y (f,G)$ is nonzero and vanishes at $p$. For $G$ of cost $O(r^5)$, $Y$-degree $O(r^2)$ and $X$-degree polynomial in $r$, the resultant has cost $O(r^6)$. Its determinant has $O(r)$ rows from $G$ and $O(r^2)$ rows from $f$. The factorial and the products of polynomial lengths contribute at most $exp(O(r^2 log r))$. The univariate root bound proves (5). Indeed each such nonzero integral polynomial has roots of modulus at most one plus its largest coefficient modulus.

== 5.1. Laurent reduction at infinity
Give $X^i Y^j$ weight $i+gamma j$, with
$ gamma=cases(3/2-1/(1000r) &"if "s<=1/3,2-1/(1000r)&"if "s>1/3). $
Then $beta<gamma<2$. The reduced denominator is $1000r$, so $f$ has a unique leading term, with monomial $X^a Y^d$. Suppose $a>0$. Put $U=ceil(10^6 r^2/a)$. Let $cal(P)$ be the ordinary monomials of weight below $U$ with $i<a$ or $j<d$. No nonzero polynomial supported there is divisible by $f$, by considering its highest-weight part.

Allow negative $X$-exponents. Starting from $cal(P)$, replace any term of nonnegative weight with $j>=d$ by terms of lower weight by subtracting a scalar multiple of $X^(i-a) Y^(j-d) f$. Let $cal(D)$ be all replaceable monomials reached in this way, including the initial ones when eligible. Each replacement along a path lowers the weight by at least $1/(1000r)$ and increases the $Y$-degree by at most $m-d<=a/gamma$. There are at most $1000r U+1$ steps on any path. Thus all $Y$-exponents are $O(r^3)$ since $a U=O(r^2)$. For each such exponent there are at most $U+1$ choices of $i$ giving weight in $[0,U)$, so $abs(cal(D))=O(r^5)$.

Instead of expanding the entire reduction, take unknown coefficients for $G$ on $cal(P)$, and one unknown $w_(i j)$ for each monomial of $cal(D)$. Impose the vanishing of every term of nonnegative weight in
$ G - sum_(X^i Y^j in cal(D)) w_(i j) X^(i-a) Y^(j-d) f. quad "(6)" $
#pagebreak()
Such a term either belongs to $cal(D)$ or has $j<d$. There are at most $abs(cal(D))+d(U+1)$ equations. Counting first the monomials with $j<d$ and then those with $i<a$ and $j>=d$ gives a surplus of at least
$ abs(cal(P))-d(U+1)>= a U/gamma -a^2/gamma -a d -gamma d(d-1)/2-d >= r^2,$
using $a,d<=200r$. The entries are zero, one or coefficients of $-f$. There are $O(r^5)$ equations and the entries cost $O(r^2)$. Section 3 therefore gives a nonzero integral solution of cost $O(r^5)$ after using the surplus of $r^2$. If $G=0$, a nonzero multiplier of maximum weight would leave its leading term uncancelled. Thus $G!=0$.

The expression (6) has only terms of weight at most $-1/(1000r)$. At the point  $f(p,q)=0$ and $q<=p^beta$, giving
$ abs(G(p,q))<=T^(O(r^5)) p^(-1/(1000r)). $
Either (5) follows or $G(p,q)=0$. The latter case finishes by the resultant because $G$ has degree at most $U=O(r^2)$ and $f$ does not divide it.

== 5.2. Poles over finite coordinates
It remains to treat $a=0$. Scale $f$ to be monic in $Y$. Its $Y^j$ coefficient has degree at most $gamma(m-j)$ in $X$. Hence the sum of the complex roots in $Y$ is affine in $X$. Their moduli are $O_(f) (abs(X)^gamma)$ for $abs(X)>=1$, by a root bound after rescaling $Y$.

Write $A=QQ[X]$ and let $y$ denote the class of $Y$ in the field $QQ(X)[Y] slash (f)$. Suppose one of
$ v=R(X,y)/X^2, quad w=H(y)/(X-1) $
is not integral over $A$, and denote it by $V_0$. The positive powers of $V_0$ are linearly independent over $QQ$ modulo the vector space $A[y]$. A dependence, scaled to have leading coefficient one, would make $V_0$ integral over $A[y]$ and hence over $A$, by monicity of $f$ and transitivity.

Take the first $4m^2+1$ positive powers of $V_0$. Write each in the basis $1,y,dots.c,y^(m-1)$ over $QQ(X)$ and subtract the polynomial part at infinity from each coordinate. In a linear combination of the remainders, require the coefficients of $X^(-1),dots.c,X^(-2m)$ in each coordinate to vanish. These give at most $2m^2$ equations. Any nontrivial combination is nonzero in the field by independence.
#pagebreak()
The initial reductions in $Y$ have at most $O(r^2)$ steps along a path, with $O(r^2)$ monomials per replacement. Before dividing by $X^j$ or $(X-1)^j$, $j=O(r^2)$, the coefficients have cost $O(r^4)$ and the $X$-degrees are $O(r^3)$. Indeed one common power of the original leading coefficient of $f$ clears all denominators. Forming the polynomial parts and the required Laurent coefficients now uses binomial coefficients at most $2^(O(r^3))$. Thus the system has cost $O(r^4)$. So do the solution from Section 3 and the scaling that makes all coefficients of the original powers and the subtracted polynomials integral.

At the point, this combination has integer value by (1). Its absolute value is at most
$ T^(O(r^4)) p^(-2m-1+beta(m-1)). $
Over the common denominator $X^j$ or $(X-1)^j$ in each coordinate, the numerator has degree at most $j-2m-1$, and $p-1>=p/2$. This yields (5) or a vanishing integer. Clearing the denominator in the latter case gives a second polynomial of $Y$-degree $O(r^2)$, $X$-degree $O(r^3)$ and cost $O(r^4)$, nonzero modulo $f$. Again the resultant finishes.

= 6. The root sum over zero and one
Now $v,w$ are integral over $A$. For complex $x$, write $y_i (x)$ for all $m$ roots of $f(x,Y)$ with multiplicity. Their values of $v,w$ stay bounded near zero and one off the displayed denominators. Indeed the monic equations of integrality hold on every branch by clearing denominators and dividing by the monic $f$.

Let $Z_i=2y_i+x-1$ and $Z=sum_i Z_i$. The sum is affine in $x$. At zero the result is
$ Z_i^2=(1+x)^2-4/t+O_(f,t) (x^2). $
If $t!=4$, the number $1-4/t$ is not a rational square. Otherwise $t(t-4)$ is an integer square, forcing $t=4$ for positive $t$ by factoring a difference of squares with value four. Thus the two possible roots at zero are conjugate and have equal multiplicity since $f(0,Y)$ is rational. For small positive $x$ the groups retain their multiplicities by continuity. Writing $z^2=1-4/t$, the two expansions are $plus.minus(z+x/z)+O_(f,t) (x^2)$. Their sum over all roots is $O_(f,t) (x^2)$.

If $t=4$, then $Z_i=plus.minus sqrt(2x)+O_(f) (x^(3/2))$ as $x$ tends to zero from above. The affine sum vanishes at zero, so $Z(x)/sqrt(2x)$ tends to zero. The integer sign imbalance therefore vanishes for sufficiently small $x$. This gives $Z=O_(f) (x^(3/2))$. In either case $Z$ vanishes identically.
#pagebreak()
At $x=1$, the roots must lie in $\{1,plus.minus upright(i)/sqrt(t)\}$ by the boundedness of $w$. Their sum vanishes by $Z(1)=0$. Taking real parts rules out the root 1. There are two cases.

*If* $s>1/3$, return to the primitive integral scaling. Thus $f(1,1)!=0$ and $g divides f(1,1)$ since the point $(p,q)$ is congruent to $(1,1)$ modulo $g$. Therefore
$ p^(1/3)<g<=abs(f(1,1))<=T^(O(r^2)). $

*If* $s<=1/3$, every $y_i-1$ stays away from zero near $x=1$. Hence $1+t y_i^2=O_(f,t) (x-1)$, and $v+t=O_(f,t) (x-1)$ by substitution. Thus $(v+t)/(X-1)$ is bounded on all branches over finite points. It tends to zero on every branch at infinity since $2gamma<3$. Each elementary symmetric function of positive order in these values is rational in $x$, has no finite pole and vanishes at infinity. Thus all of them are zero, forcing $v=-t$ and contradicting $R(p,q)>0$. No bound for the radii of the neighborhoods is needed.

This proves (5). It implies $B(s)log p<=log q+(log p)/r+O(r^6 log T)$. For $T<=p$, set $r=max(10,ceil(((log p)/(log T))^(1/7)))$. For $T>p$, use $B(s)<=2$ directly. This proves (2). For (3), use $r=max(10,ceil(1/epsilon))$ and $(4/3-1/r)^(-1)<=3/4+epsilon$. #h(1fr) $square$

= 7. The endpoint at large common divisor
For an integer $j>=1$ let $u_0=j+1$, $p=1+3j u_0$ and $q=p^2-(p-1)u_0$. Then $q>p$, $p-1 divides q-1$ and $p+q equiv u_0+p(1-u_0) mod p^2$. At $t=3$ this gives
$ R(p,q) equiv 1+3(u_0-1)u_0-3p((u_0-1)^2+u_0^2)=-2p^2 mod p^2. $
Consequently (1) holds, $s$ tends to one and $p/sqrt(q)$ tends to one. For $j=1,2$ the pairs $(7,37)$ and $(19,307)$ consist of primes. At $j=1$, $M=571$ in (4), and the extra divisor 571 fails its own congruence. The family proves sharpness only at this endpoint of the integer problem.

#heads[References and scope]
#text(size:10pt)[
\[1\] J. M. Grau and R. Sánchez Galán, #link("https://arxiv.org/abs/2612.08266v1")[_Size and counting bounds for Giuga's primality conjecture_], arXiv:2612.08266v1, 2026, §S6.1, p. 28. \
\[2\] Y. Yu, #link("https://doi.org/10.5281/zenodo.24803880")[_Giuga's conjecture (Giuga, 1950) — lower bounds from fixed prime-divisor patterns_], Zenodo preprint, 2026. \
\[3\] P. Walsh, #link("https://doi.org/10.4064/aa-62-2-157-172")[_A quantitative version of Runge's theorem on diophantine equations_], Acta Arith. 62 (1992), 157–172, and #link("https://doi.org/10.4064/aa-73-4-397-398")[corrections], 73 (1995), 397–398.

The computational checks were internal. No external peer review is recorded.
]
