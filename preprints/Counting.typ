#set document(title: "Counting integers with near-integral sums of prime reciprocals", date: none)
#let ink = rgb("#142c37")
#let teal = rgb("#30465c")
#let pale = rgb("#f3f5f7")
#let label(body) = text(font: "Helvetica Neue", weight: "bold", size: 9pt, tracking: .6pt, fill: teal, body)
#set page(paper: "us-letter", margin: (x: 0.98in, top: 0.93in, bottom: 0.93in),
  header: [#label[NUMBER THEORY] #h(1fr) #label[AGOH–GIUGA #h(4pt) / #h(4pt) COUNTING RESULTS]],
  footer: [#line(length: 100%,stroke: (paint: teal, thickness: 0.5pt))
    #text(size: 8pt, fill: ink)[Generated primarily by Claude and ChatGPT #h(1fr) 28 Dec 2026 #h(1fr) Asymptotic estimates #h(1fr) #context counter(page).display("1 / 1",both: true)]])
#set text(font: "Libertinus Serif", size: 11.75pt, fill: ink, lang: "en")
#set math.equation(numbering: "(1)")
#set par(justify: true, leading: .64em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(above: 15pt, below: 8pt)[
  #text(font:"Helvetica Neue",weight:"bold",fill:teal,size:15pt)[#counter(heading).display() #it.body]]
#let theorem(body) = block(width:100%,fill:pale, inset:(x:14pt,y:12pt),stroke:(left:2pt+teal),body)
#let tab = table.with(stroke: (x,y) => (bottom: .3pt + rgb("#b7cecc")), inset: (x:8pt,y:6pt), fill: (_,y)=>if y==0 { pale })
#let chapter(title) = block(below:9pt)[#text(font:"Helvetica Neue",size:20pt,weight:"bold",hyphenate:false,tracking:-.2pt)[#title]]
#let sub(title) = block(above:11pt,below:4pt)[#text(font:"Helvetica Neue",size:13pt,weight:"bold",fill:teal)[#title]]
#let eyebrow(body) = block(below:5pt)[#label[#body]]
#let note(body) = block(inset:(x:10pt,y:8pt),width:100%,stroke:(left:.95pt+teal),fill:rgb("#f3f5f7"))[#text(size:10pt)[#body]]
#let gridtab = table.with(stroke: (x,y) => (bottom: .3pt + rgb("#b7cecc")), inset: (x:6pt,y:4.6pt), fill: (_,y)=>if y==0 { pale })

#let lg = math.op("log")
#let Lplus = math.op("log" + text(baseline:2pt,size:8pt)[+])
#let eu = $upright(e)$
#let bigO = math.op("O")
#let iff = $arrow.l.r.double$
#let lcm = math.op("lcm")
#let radop = math.op("rad")
#let res = math.op("Res")
#let small(body) = text(size:10.25pt,body)
#eyebrow[ANALYTIC NUMBER THEORY  /  28 DECEMBER 2026]
#text(size:24pt,weight:"bold",tracking:-.4pt,hyphenate:false)[Counting integers with near-integral \ sums of prime reciprocals]
#v(7pt)
Let $f(n)=sum_(p divides n) 1/p$, with each prime divisor counted once. Let $H(x,B)$ count integers $2<=n<=x$ for which $abs(f(n)-a)<=B/n$ for some positive integer $a$. Use natural logarithms throughout and put $L=log x$, $r=log L$.
#theorem[
*Theorem 1.* For some absolute $c>0$, uniformly for real $B>=1$,
$ H(x,B) ≪ B sqrt(x) exp(-c L^(1/3) r^(2/3)). $ <main>
This estimate is asymptotic. It allows repeated prime factors and every positive index $a$.
]
For $B=sqrt(x)$ the proportion of integers in this set decays faster than every fixed negative power of $log x$. Requiring a positive integer matters. With $a=0$ allowed, every prime would qualify at $B=1$.

#sub[Two applications to Giuga’s question]
The composite integers with $p^2 divides n-epsilon p$ at every $p divides n$, for a fixed sign $epsilon=plus.minus 1$, all contribute to $H(x,1)$. This gives a saving beyond all powers of $log x$ over the square-root estimate. The positive sign includes every composite solution to Giuga’s power-sum congruence. The proof combines two congruences for one omitted divisor to place small rational points on a common curve.

Let $G(x)$ count these power-sum solutions, which must also satisfy $p-1 divides n-1$ at each prime. A stronger estimate holds for this smaller set. Write $v=log r$, $w=log v$, and define $s>1$ by $integral_1^s eu^t/t dif t=r$.
#theorem[
*Theorem 2.* For an absolute $C$ and all sufficiently large $x$,
$ G(x) <= sqrt(x) exp(-L/(2r) (s-C v^2/r)), quad s=v+w+(w-1)/v+O(w^2/v^2). $ <full>
]
Both bounds still grow with $x$. They leave open whether $G(x)$ is ever positive.
#pagebreak()
#chapter[The two kinds of divisibility]
For composite $n$ the congruence $sum_(j=1)^(n-1) j^(n-1) equiv -1 mod n$ holds exactly when
$ p^2 divides n-p, quad p-1 divides n-1 quad (p divides n). $ <local>
For a prime $p divides n$ append the zero term at $j=n$ and split the sum into $n/p$ complete blocks modulo $p$. Each contributes $-1$ if $p-1 divides n-1$ and zero otherwise by cyclicity of the nonzero residues. The first condition in @local forces squarefreeness, so testing every prime suffices.

For either sign, the conditions $p^2 divides n-epsilon p$ imply squarefreeness. For composite $n$, the positive integer $n f(n)-epsilon$ is a multiple of each prime divisor by reduction modulo that prime. Thus $f(n)=a+epsilon/n$ for a positive integer $a$.

#sub[Fixing the error]
First fix any nonzero integer $t$, with a bound uniform in $t$. On $x/2<n<=x$ consider squarefree $n>1$ with
$ f(n)=a+t/n, quad a in ZZ_(>=1), quad abs(t)<n/q, quad q=max_(p divides n) p. $ <fixed>
Such $n$ is composite. Write $k=omega(n)$ for its number of prime factors. As $abs(t)/n$ is below every prime reciprocal, $a<=k$ and every proper subset of the primes has sum strictly below $a$. The argument uses two facts.

+ For any divisor $b$ of $n$, reduction at each $p divides b$ gives $n equiv t p mod p^2$. The Chinese remainder theorem fixes one residue of $n$ modulo $b^2$. This gives at most $1+x/b^2$ candidates for any given $b$.
+ For a prime $p divides n$, take $P$ to be the product of all smaller prime divisors of $n$. The positive difference $a-f(P)$ has denominator dividing $P$ and is bounded by the remaining terms and $abs(t)/n$. Hence
$ 1/P<= a-f(P)<(k+1)/p, quad p<(k+1)P. $ <prefix>

Put $W=log(k+1)$. In each ascending prefix product the logarithms of the divisors leave gaps of at most $W$. Indeed, appending a new prime to $P$ retains the old divisors and adds their multiples by the prime. Any gap between the two ranges is covered by @prefix. The same argument starts at $P=1$.
#pagebreak()
#chapter[A split near the square root]
Write $T=(log n)/2$, $T_0=L/2$. Process primes in decreasing order. Multiply a prime into $d$ if the running log product will stay at most $T$, and put it in $e$ otherwise. Begin with $d=e=1$. Call the two actions accepting and skipping. At every stage the residual $T-log d$ is at most the sum of the logs still to be processed plus $W$. Accepting preserves this inequality. On skipping, the residual is below the skipped log, so @prefix preserves the inequality too. Finally
$ d e=n, quad 0<=T-log d=log e-T<=W. $ <greedy>

#sub[Discarding very large factor counts]
Use the elementary estimates
$ sum_(p<=y) (log p)/p=log y+O(1), quad sum_(p<=y) 1/p=log log y+O(1). $ <mertens>
The first follows by taking logarithms in $floor(y)!$. The binomial coefficient $binom(2m,m)$ gives $sum_(m<p<=2m) log p <= 2m log 2$, hence $sum_(p<=y) log p ≪ y$ by summing over successive halves. Rounding the first-power contributions to $y/p$ thus costs $O(y)$ in the log factorial. Higher powers cost at most $y sum_p log(p)/(p(p-1))=O(y)$. Comparing the log factorial to the integral of $log t$ proves the first estimate. Partial summation gives the second.

Let $K=floor((L/r)^(1/3))$. For $k>K$, some $b in {d,e}$ has at least $l=floor(K/2)$ distinct primes. By $k<=L/log 2$ both divisors are at most $D_0=3L sqrt(x)$ and at least $sqrt(x/2)/(3L)$. Counting multiples of products of $l$ distinct primes bounds the possible $b$ by
$ D_0 frac((sum_(p<=D_0) 1/p)^l,l!) <= D_0 (2 exp(1)r/l)^l. $
With $O(L^2)$ choices of $n$ per $b$ this is $sqrt(x) exp(-Omega(K r))$, since $log(l/r)∼r/3$. Here $K r ∼ L^(1/3) r^(2/3)$. Thus this part satisfies the desired estimate.
#note[The error $t$ is held fixed only for this count. The reduction on page 9 will sum over the admissible errors and remove the assumptions in @fixed.]
#pagebreak()
#chapter[If a subproduct is close to the midpoint]
Take $k<=K$, $w_0=L/(10^11 K^2)$ and $U=L/(100K)$. Thus $w_0$ has order $L^(1/3)r^(2/3)$ and $r=o(w_0)$. Suppose some nonempty product $C$ of prime factors of $n$ satisfies
$ u>=U, quad abs(log C-T)<=u/2-w_0, quad u=min_(p divides C) log p. $ <mid>
The condition allows $C$ on either side of $sqrt(n)$. Put $h=floor(u)$ and $j=floor(log C-T_0)$. Then $abs(j)<=h/2-w_0+3$.

#sub[Recovering a missing divisor]
All prime factors below $exp(u)$ form an ascending prefix disjoint from $C$. By @prefix its log product is at least $u-W$. Using the divisor gaps, choose from this prefix a divisor $B_1$ with
$ h/2-w_0/4-W<=log B_1<=h/2-w_0/4. $
Write $n=A B_1 C$. Given $A,a,h$, the divisor $B_1$ is uniquely determined whenever it exists. Indeed
$ abs(f(B_1)-(a-f(A)))<= (K+1) exp(-h). $
For squarefree $b$, the reduced denominator of $f(b)$ is exactly $b$, since $b f(b)$ reduces to $b/p != 0 mod p$ at each prime $p divides b$. This holds for $b=1$ as well. Hence distinct possible $B_1$ give fractions separated by at least $exp(-h+w_0/2)$, more than twice the error.

#sub[Counting from either side]
For fixed $a,h,j$, the number of possibilities for $A$ is at most
$ exp(T_0-j-h/2+w_0/4+W). $
Once $A B_1$ is known the fixed square modulus gives at most $1+x/(A B_1)^2 ≪ 1+exp(2j)$ possibilities for $n$, as $n>x/2$ and $C<exp(T_0+j+1)$. Multiplication gives a count bounded by
$ ≪ sqrt(x) exp(abs(j)-h/2+w_0/4+W) ≪ sqrt(x) exp(-3w_0/4+W). $
There are $O(K L^2)$ choices of the three integer parameters. Even after summing them the contribution is negligible.
#note[What remains is a restriction on every subset of the same prime factors. No nonempty subproduct with least prime log $u>=U$ can come within $u/2-w_0$ of the midpoint $T$ on the logarithmic scale.]
#pagebreak()

#chapter[Finding a second way to split the factors]
Assume no subset satisfies @mid. The largest prime must be accepted by the decreasing procedure. Otherwise its log would be in $(T,T+W/2]$ by @prefix, giving @mid. At a skip of log $u>=U$, let $C$ denote the product accepted so far and put $H=T-log C$. Every prime in $C$ has log at least $u$. Apply the failure of @mid to $C$, then to the product of $C$ with the skipped prime. As the second log product exceeds $T$, this gives
$ u/2-w_0< H < u/2+w_0. $ <residual>

#sub[Choosing a skip]
Some skip satisfies $L/(50 K)<=u<=T/10$. If no skip exceeds $T/10$, the first skipped log is at least $(log e)/k>=T/K$ by @greedy. Otherwise take the last skip above $T/10$, of log $v$. The remaining primes have log sum at least $v-W$ by @prefix. At most $v/2+w_0$ of this can be accepted by @residual, so the total still to be skipped exceeds $T/20-w_0-W>L/50$. The next skip has log at least $L/(50K)$ and at most $T/10$, as claimed.

Choose such a skip and the corresponding $C$. Put $h=floor(u)$, so
$ L/(51K)<=h<=T_0/10, quad w_0=o(h). $
Among the divisors of the ascending prefix strictly below this skip, use @prefix and the divisor gaps to choose $D$ with
$ h/2+20w_0-W<=log D<=h/2+20w_0. $ <window>
This prefix is disjoint from $C$. Write $n=A D C$. Since $log A=T+H-log D$, it follows that
$ T_0-22w_0<=log A<=T_0-18w_0. $ <save>

#note[The number of possible $A$ is now exponentially smaller than $sqrt(x)$. The price is that the reciprocal sum alone might allow several divisors $D$. A point count on a curve bounds that ambiguity, with $A,a,h$ fixed. Every relevant prime of $C$ is at least $exp(h)$.]
#pagebreak()
#chapter[Encoding the divisor in two coordinates]
For fixed $A,a,h$ the residue of $n$ modulo $A^2$ gives
$ n/A=Z_0+A j, quad 0<=Z_0<A, quad 0<=j<=x/A^2<=exp(44w_0). $ <jval>
Here $Z_0$ is fixed and coprime to $A$ by squarefreeness of $n$. Let $alpha=a-f(A)$. The error in @fixed gives $abs(f(D)-alpha)<=(K+1)exp(-h)$ by summing over $C$. Thus $(D,D f(D))$ is a primitive integer point $(b,c)$ in the parallelogram
$ abs(b)<=X=exp(h/2+20w_0), quad abs(c-alpha b)<=Y=exp(-h/2+21w_0). $ <box>
If all integer points in @box are collinear, primitivity gives at most one with $b>0$. Then $log(A D)=T+H>T_0$ and the square modulus fixes $n$.

#sub[A lattice basis inside the parallelogram]
Otherwise choose two independent integer points $(b_1,c_1),(b_2,c_2)$ with minimal positive absolute determinant. They form a basis of $ZZ^2$. Indeed, if the determinant exceeded one, take an integer point outside the lattice they generate. Subtract nearest integer multiples in both basis directions. The result is nonzero and still lies in @box by convexity and central symmetry. With at least one original vector it gives a nonzero determinant at most half the minimum.

For any admissible $D$, write
$ (D,D f(D))=m(b_1,c_1)+l(b_2,c_2). $
The integers $m,l$ are coprime. Shear by $(b,c) arrow.r (b,c-alpha b)$, preserving determinants. Cramer’s rule then gives $abs(m), abs(l)<=2X Y<=exp(42w_0)$. If $l=0$ there is at most one positive $D$, giving at most one $n$. For $l!=0$ count the pairs $(m/l,j)$.

#sub[One rational point shared by all candidates]
Since $Y<1$ neither basis vector has zero first coordinate. Set $R_0=-b_2/b_1$ and $J_0=-Z_0/A$. Thus $gcd(b_1,b_2)=1$ and $1<=(abs(b_1)+abs(b_2))Y$. Hence the height $H_0=max(abs(b_1),abs(b_2))$ satisfies
$ exp(h/2-22w_0)<=H_0<=exp(h/2+20w_0). $ <hzero>
#pagebreak()
#chapter[Producing a curve of sufficient degree]
Let $d=ceil(32 L/h)<=1700K$. There is a nonzero integer polynomial $F(R,J)$ of degree at most $d$ in each variable with
$ F(R_0,J_0)=0, quad norm(F)_infinity<=exp(h/8), $
where the norm is the largest absolute coefficient. To see this, let each coefficient range from zero to $floor(exp(h/8))$. The evaluations multiplied by $b_1^d A^d$ are integers of absolute value at most
$ (d+1)^2 exp(h/8) H_0^d A^d. $
There are at least $exp((d+1)^2 h/8)$ coefficient vectors, more than the possible scaled values because $log H_0+log A<L$ and $d h>=32 L$. Subtract two with equal values.

#sub[Choosing one factor before reducing modulo a divisor]
Take a primitive irreducible factor $F_0$ over $ZZ$ vanishing at $(R_0,J_0)$. Thus $norm(F_0)_infinity<=exp(h/7)$ for sufficiently large $x$. Indeed substitute $R=z$, $J=z^(d+1)$. No two monomials coincide in the polynomial or its factors. The resulting nonzero univariate polynomial has degree at most $N=d^2+2d=o(h)$, since $K^3/L<=1/r$.

An integer factor of a polynomial of degree $N$ and height $M$ has coefficients at most $2^N sqrt(N+1) M$. For detail, multiply the absolute leading coefficient by $product_rho max(1,abs(rho))$ over the roots with multiplicity. This quantity is multiplicative and at least one for integer polynomials. Its logarithm is the mean log modulus on the unit circle by Jensen’s formula. Thus it is at most the Euclidean norm of the coefficients by the quadratic mean bound. Expanding the factor now gives the stated estimate, proving the height claim.

#sub[Using the exact denominators]
The total degree $s$ of $F_0$ is at least twelve. Otherwise no nonzero coefficient polynomial in $R$ could vanish at $R_0$, by @hzero and the rational root test. Substitute $R_0$ and clear $b_1$ to the degree in $R$. The result is a nonzero integer polynomial in $J$ with each coefficient at most
$ 12exp(h/7) H_0^11 < A $
in absolute value, by @save, @hzero and $h<=T_0/10$. This is impossible since $J_0$ has reduced denominator $A$.
#pagebreak()
#chapter[From modular vanishing to an exact zero]
Write $d_R,d_J$ for the degrees of $F_0$ in its two variables. For the same divisor $D$ the result is
$ m b_1+l b_2=D, quad Z_0+A j=D C. $ <common>
Modulo each prime factor of $D$, the pair $(m,l)$ is proportional to $(-b_2,b_1)$ by coprimality of $b_1,b_2$. Likewise $(j,1)$ is proportional to $(-Z_0,A)$ since $gcd(A,D)=1$. Homogenize $F_0$ separately in the two coordinate pairs. It vanishes at the integer representatives of $(R_0,J_0)$, hence on the two reduced pairs at each prime.

#note[This argument still works if a prime of $D$ divides $l$ or $b_1$. It uses no modular division by either of these numbers.]
As $D$ is squarefree this proves $D divides l^(d_R) F_0(m/l,j)$. Its absolute value satisfies
$ abs(l^(d_R) F_0(m/l,j)) <= (d+1)^2 exp(h/7+88d w_0)<exp(h/2)<=D. $
Here $d w_0/h<=86700/10^11$ by the bounds on $d,h$. Thus the integer vanishes, and the same curve $F_0=0$ contains every relevant pair.

#sub[Counting points using the full projective height]
The projective closure is an integral plane curve over $QQ$ of degree $12<=s<=2d$. The points have homogeneous coordinates $[m: l j: l]$, hence projective height at most $V=exp(88w_0)$ by @jval and the determinant bounds. By #link("https://rcluckers.perso.math.cnrs.fr/prints/Cast-Cl-Ditt-Nguy.pdf#page=5")[Castryck, Cluckers, Dittmann and Nguyen, Theorem 2], their count is
$ ≪ s^4 V^(2/s)<=exp((44/3)w_0+O(r)). $
Each $j$ fixes $n$. Including the collinear and $l=0$ cases, multiplying by the number of $A$ in @save, then summing over $O(K L)$ choices of $a,h$, gives a count
$ ≪ sqrt(x) exp(-(18-44/3) w_0+O(r)). $
Together with the earlier estimates this proves the desired bound on $x/2<n<=x$ at every fixed nonzero error, with absolute constants independent of that error.
#pagebreak()

#chapter[Integers with arbitrary prime powers]
For the initial signed conditions it suffices to sum the fixed-error estimate over dyadic intervals down to $sqrt(x)$. The log of the logarithm changes by $O(1)$ and the square-root factors sum geometrically. Below $sqrt(x)$ the elementary divisor split at that smaller height gives $O(x^(1/4)log x)$ by choosing the larger divisor. The more general bound @main follows as well.

#sub[Reducing to a fixed error]
Write $n=d m$ with $m=radop(n)>1$, the product of the distinct prime divisors. Then $f(n)=f(m)$. The discrepancy $m(f(m)-a)$ is a nonzero integer by the reduced denominator property, so $d<=B$.

Starting at $m$, remove the largest prime $q$ of the current squarefree number $M$ while $M>1$ and the discrepancy $t=M(f(M)-a)$ has $abs(t)>=P=M/q$. The new discrepancy is
$ t'=P(f(P)-a)=(t-P)/q, quad abs(t')<=2abs(t)/q. $
It stays nonzero even at $P=1$ since then it is $-a$. If $s$ is the product of the removed primes, the terminal number is 1 or satisfies @fixed with
$ 0<abs(t)<=frac(2^(omega(s))B,d s). $

#sub[Summing over the removed factors]
For terminal numbers at most $x^(1/3)$, there are at most $x^(1/3)$ choices per $d,s$ and the upper bound for $abs(t)$ must be at least one. This part contributes
$ ≪ x^(1/3) B sum_(d<=x) 1/d product_(p<=x)(1+2/p) ≪ x^(1/3) B L^3. $
For larger terminal numbers use the dyadic estimate up to $x/(d s)$ at each possible nonzero error. All these intervals have upper endpoints $y$ with $(log y)^(1/3)(log log y)^(2/3) ≫ L^(1/3)r^(2/3)$. Shrink $c$ by an absolute factor if necessary. Their square-root factors sum to $O(sqrt(x/(d s)))$. The cost beyond the right side of @main is bounded by an absolute constant from
$ sum_(d>=1)d^(-3/2) product_p (1+2p^(-3/2))<infinity. $
This proves Theorem 1 uniformly in $B$. #h(1fr) $square$
#pagebreak()

#chapter[Adding the conditions on the shifts]
*Proof of Theorem 2.* Keep $L=log x$, $r=log L$, $v=log r$, $w=log v$. Let $I(t)=integral_1^t eu^z/z dif z$ and $I(s)=r$. Two integrations by parts give
$ I(t)=eu^t/t (1+1/t+O(t^(-2))). $
For instance split the remainder integral at $t/2$ to bound it by $O(eu^t/t^3)$. As $t$ tends to infinity this gives $s∼v$, $eu^s∼r v$ and $s-log s+1/s+O(1/s^2)=v$. Substitution gives the expansion in @full because $I'(s)/I(s)$ tends to one.

#sub[Two bounds for small exponents]
Set $a=s-v^2/r$, $eta=a/r$, $sigma=1-eta$ and $T=exp(eta L)$. Now $a∼v$, $L^eta=eu^a∼r v$, $sigma>3/4$ and
$ I(a)=r-(1+o(1))v^2, $
since $I'(t)∼r$ uniformly between $a$ and $s$. For $m>=1$ define
$ V(m)=sum_(d divides m)d^(-sigma), quad E(m)=product_(p-1 divides m)(1+p^(-sigma)). $
Write $V_*,E_*$ for the separate maxima over $m<=T$. The claim is
$ V_*<= L/r^4, quad E_*<=exp(V_*). $ <prod>
The second estimate follows by summing over the different divisors $p-1$. For the first, expand the geometric factors at the primes dividing $m$. Higher powers cost $O(1)$ since $sigma>3/4$, giving $log V(m)<=sum_(p divides m) p^(-sigma)+O(1)$. At most $eta L/r$ of the primes exceed $L$, contributing at most $eta eu^a/r=O(v^2/r)$. For the others use @mertens by partial summation,
$ sum_(p<=L)p^(-sigma)=integral_(log 2)^r eu^(eta t)/t dif t + O(1+eu^a/r)=I(a)+O(v). $
The weight has just one minimum, so its variation is bounded by the sum of its endpoint values. For the last equality substitute $z=eta t$. The part below 1 costs $O(1+log(1/eta))$. The loss of order $v^2$ in $I(a)$ dominates $4v$ and the error of order $v$, proving @prod.
#pagebreak()
#chapter[Summing unordered sets of products]
For squarefree $b$, put $lambda(b)=lcm_(p divides b)(p-1)$ and $lambda(1)=1$. Uniformly for $y>=1$,
$ sum_(b>=y, lambda(b)<=T)^("squarefree") 1/b <= y^(-eta) exp(O(L v^2/r^2)). $ <weighted>
Let $F(m)$ sum $b^(-sigma)$ over squarefree $b$ with $lambda(b)=m<=T$. Factor $m=m_0 R$, where $m_0$ contains all powers of primes at most $L$, and $R$ contains the remaining full powers. For a given $b$, assign each full prime power in $R$ to the least prime $p divides b$ for which it divides $p-1$.

Multiply together all powers with the same witness prime, obtaining a product $D$. These products constitute an unordered set $cal(D)$ of distinct pairwise coprime integers above $L$, with product $R$. Take the empty set for $R=1$. At each $D$ the possible witnesses cost at most
$ sum_(D divides p-1, p-1 divides m) p^(-sigma)<= D^(-sigma) sum_(d divides m/D)d^(-sigma) <=D^(-sigma) V_*. $
The other primes cost at most $E_*$. Allowing extra choices gives $F(m)<= E_* sum_(cal(D)) product_(D in cal(D)) V_* D^(-sigma)$. Crucially the set of products already determines $R$ and the partition into groups by unique factorization. No ordering of the groups has to be counted.

#sub[A weight that can tend to zero]
Use $m^(-2eta)$ and relax to all finite sets of integers above $L$. Since $sigma+2eta=1+eta$, it follows that
$ sum_(m<=T)m^(-2eta) F(m)<= E_* product_(p<=L)(1-p^(-2eta))^(-1) product_(D in NN, D>L)(1+V_* D^(-1-eta)). $
The final log product is $O(V_* L^(-eta)/eta)=O(V_*)$ as $L^(-eta)/eta∼1/v^2$. In the first product, primes up to $sqrt(L)$ contribute $O(sqrt(L)log(1/eta))$ in the logarithm. Above this $p^(-2eta)<=eu^(-a)$, so the remainder costs $O(sum_(2<=j<=L) j^(-2eta))=O(L eu^(-2a))=O(L/(r^2 v^2))$.

The whole bound is $exp(O(L/r^2))$ by @prod. Removing the weight costs at most $T^(2eta)=exp(2eta^2 L)$. Now use $1/b<=y^(-eta)b^(-sigma)$ for $b>=y$ to obtain @weighted.
#pagebreak()
#chapter[Recovering the complete integer]
Every divisor $d$ of a composite solution $n$ to @local fixes $n$ modulo $d^2 lambda(d)$, since $lambda(d) divides n-1$ is coprime to $d$. Suppose $sqrt(x)<n<=x$ and $b$ is a product of the largest few prime factors, possibly empty, with $b^2 lambda(b)<=x$. By @prefix applied to the prefix $n/b$, choose a divisor $d$ of $n$ divisible by $b$ with
$ sqrt(x/lambda(b))<=d<=(k+1)sqrt(x/lambda(b)). $ <choice>
Indeed the desired scale $sqrt(x/lambda(b))/b$ lies between 1 and $n/b$. The square times the exponent of $d$ is at least $x$, so each such $d$ determines at most one solution. Using $b=1$ first gives $G(x) ≪ sqrt(x)log x$. At $sqrt(x)$ this makes the smaller range negligible.

#sub[Splitting by the exponent of a final product]
If any such $b$ has $lambda(b)>T$, @choice gives in total $O(L sqrt(x/T))$ possibilities for $d$. This includes the case of a largest prime $p$ with $p-1>T$. Indeed $p^2(p-1) divides n-p$ by @local and $n>p$, so $b=p$ qualifies.

Otherwise all primes are $<=T+1<=2T$. Set $y=sqrt(x)/(4T^2)$. Multiply the prime factors in descending order to form $b$, stopping the first time $b>=y$ or $lambda(b)>T$. The previous product was below $y$ with exponent at most $T$. Thus $b<=2T y$ and $lambda(b)<=T^2$, giving $b^2 lambda(b)<=x$. It remains to treat $b>=y$ with $lambda(b)<=T$. @choice gives multiples of $b$ up to $O(L sqrt(x))$. Summing by @weighted gives
$ ≪ L sqrt(x) y^(-eta) exp(O(L v^2/r^2))=sqrt(x) exp(-eta L/2+O(L v^2/r^2)). $
The first case has the same upper bound. Substitute $eta=(s-v^2/r)/r$ to obtain @full. #h(1fr) $square$

#note[*Comparison.* #link("https://arxiv.org/abs/2612.08266v1")[Grau and Sánchez Galán, Theorem 1] give the square-root bound for the positive signed condition and a leading bracket $v+o(v)$ for the full case as part of a larger family. The argument uses their divisor construction. The unordered summation here concerns the original congruence.]
