#set document(title:"Carmichael numbers satisfying almost all Giuga congruences", date: none)
#let ink = rgb("#142c37")
#let teal = rgb("#30465c")
#let pale = rgb("#f3f5f7")
#let imprint(body) = text(font: "Helvetica Neue", weight: "bold", size: 9pt, tracking: .55pt, fill: teal, body)
#set page(paper: "us-letter", margin: (x: .98in, top: .93in, bottom: .93in),
  header: [#imprint[NUMBER THEORY] #h(1fr) #imprint[AGOH–GIUGA #h(4pt) / #h(4pt) CONDITIONAL RESULT]],
  footer: [#line(length: 100%,stroke: (paint: teal, thickness: 0.5pt))
    #text(size: 8pt, fill: ink)[Generated primarily by Claude and ChatGPT #h(1fr) 28 Dec 2026 #h(1fr) Conditional on (S) and (G) #h(1fr) #context counter(page).display("1 / 1",both:true)]])
#set text(font: "Libertinus Serif", size: 11pt, fill: ink, lang: "en")
#set math.equation(numbering:none)
#set par(justify:true, leading:.56em)
#set heading(numbering:"1.")
#show heading.where(level:1):it=>block(above:12pt,below:8pt)[
 #text(font:"Helvetica Neue",weight:"bold",fill:teal,size:15pt)[#counter(heading).display() #it.body]]
#let boxnote(body) = block(width:100%,fill:pale,inset:(x:13pt,y:10pt),stroke:(left:2pt+teal),body)
#let bigO = math.op("O")
#let li = math.op("li")
#let lcm = math.op("lcm")
#let ord = math.op("ord")
#let scrQ = $cal(Q)$
#let leg(x) = text(weight:"bold",fill:teal,x)
#show link: it=>text(fill:teal,it)
#text(size:22pt,weight:"bold",tracking:-.25pt,hyphenate:false)[Carmichael numbers satisfying\ almost all Giuga congruences]
#v(5pt)
A composite solution of Giuga’s power-sum congruence must be a Carmichael number $N$ satisfying $N/p equiv 1 mod p$ at *every* prime divisor. This note shows how closely one can approach that condition, assuming two explicit analytic estimates.

Write $P$ for the prime divisors, $k=abs(P)$, $L=lcm_(p in P)(p-1)$ and $mu=sum_(p in P)1/p$. Let $F$ be the subset where $N/p equiv.not 1 mod p$. All logarithms are natural unless a base is displayed.

#boxnote[
 *Theorem.* Assume (S) and (G) below. Fix integers $m,D>=1$, $H>=2$, a real $A>=1$ and $0<epsilon<1$. There are Carmichael numbers with $k$ and $min P$ tending to infinity for which
 $ H divides L divides N-1, quad k equiv m+1 mod 8, quad 1/N < mu-m < k^(-A), $
 $ 1 <= abs(F) <= epsilon k, quad sum_(p in F) 1/p = o(k^(-A)). $
 Some $B divides L$ satisfies $B>=k^D$, $lcm(1,dots,floor(D log k))^D divides B$ and
 $ mu equiv m+1 mod B^D. $
 Fractions in this congruence are read by inversion of their denominators.
]

In particular the failing fraction can tend to zero by diagonal choice. The construction supplies no constant bound on the number of failures. Here $m$ is the integer approached from above by the sum of reciprocals. For squarefree $N$, reducing $N mu=sum_(p in P) N/p$ modulo each $p$ shows that $F$ is empty exactly when $mu-1/N$ is integral. The strict inequalities above rule out that equality.

*Why the count matters.* A small failing fraction by reciprocal weight alone allows many failures at very large primes. The proof controls their number by selecting the correction primes in two short samples. Both bounds concern the same integers.

= The analytic assumptions

*(S) Smooth predecessors.* For every fixed $0<beta<1/4$, at least $X^(1-o(1))$ primes $q$ in $(2X,5X]$ have every prime factor of $q-1$ at most $X^beta$. This is #link("https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Weighted-Dilation-Graphs-Smooth-Shifted-Primes-and-Totient-Fibers-September-24-2026/build/sections/00-introduction.tex")[OpenAI, _Weighted dilation graphs, smooth shifted primes and totient fibers_, Theorem 1.2]. No uniformity in $beta$ is used.

*(G) Prime characters.* Uniformly for every Dirichlet character $chi$ modulo $d$ and $x>=2$,
$ sum_(p<=x) chi(p)=bold(1)_(chi " principal") li(x)+bigO(sqrt(x) log^2(d x)). $
The sum runs over primes. This follows by removing prime powers and partial summation from the #link("https://scholar.harvard.edu/files/pspark/files/bv.pdf#page=3")[standard Dirichlet GRH estimate for $psi(x,chi)$]. Condition (G) is an explicit hypothesis, including for $d>x$. The #link("https://alpo.ge/remark.pdf")[Alpöge and Claude announcement] motivated its use. Neither external proof has been independently established here.

#pagebreak()
= Scales and the correction primes

First impose the product and sum conditions in a group large enough for every candidate core. This reveals a small family of characters on which the later correction primes may give little freedom. Then choose the core to meet those constraints. Two disjoint sets of correction primes solve the remaining equations.

*Parameter order.* Put $h=lcm(1,dots,max(8,H))$. Section 4 chooses constants $c,a>0$ with $a<=1/8$, depending only on $m,H$. Take fixed
$ s>max(1,50/(c epsilon)), quad T=12D^3, quad r in NN, quad r>4A+4, quad C=r+5>4s+2T+20. $
Let $Y$ tend to infinity, and put $X=Y^C$. The ordinary primes of the core will lie in $(Y^a,2Y]$. Define $cal(Q)$ to be the primes in $(2X,5X]$ with every prime factor of $q-1$ at most $Y^(a/2)$. By (S) with $beta=a/(2C)$, both halves $cal(A),cal(C)$ of any nearly equal partition of $cal(Q)$ have size $Y^(C-o(1))$. These primes conflict neither with one another nor with the core. No prime of one set can divide a prime of the other minus one.

Use the moduli
$ M=lcm(1,dots,floor(2Y),thin q-1: q in cal(Q)), quad
 U=lcm(1,dots,floor(10D log Y)), $
$ V=2^(floor(0.004 log_2 Y)), quad B=lcm(V,U^D), quad W=B^D. $
Since the log lcm through $x$ is $psi(x) ∼ x$, $log M<=(2+o(1))Y$. Extra prime powers from $cal(Q)$ cost only $bigO(Y^(a/2) log Y)$ in the logarithm. Also $log U=(10D+o(1))log Y$, $W<=Y^T$ eventually and $B divides M$. Indeed each maximal prime power of $U$ is at most $10D log Y$ and its $D$th power is less than $2Y$ eventually.

*Character tests.* In $G_*=(ZZ slash M)^times times ZZ slash W times ZZ slash 8$, attach $v(q)=(q,q^(-1),1)$ to $q in cal(Q)$. With $e(u)=exp(2pi i u)$, write a character of $G_*$ as $gamma=(chi,t,b)$ and put
$ e(xi_q)=gamma(v(q))=chi(q) e(t q^(-1)/W+b/8), quad d_t=W/gcd(t,W). $
In the phase, inversion is modulo $W$. A character is exceptional if
$ frac(1,abs(cal(A))) sum_(q in cal(A)) norm(xi_q)^2 < Y^(-0.10), $
where the norm is distance to the nearest integer.

*Gauss sum bound.* On uniform units modulo $lcm(M,W)$ the mean of $e(xi_q)$ vanishes unless $chi$ factors through $d_t$, by averaging over fibers. Otherwise its absolute value is at most $sqrt(d_t)/phi(d_t)$. To see this, invert the summation variable. For the resulting Gauss sum all $phi(d_t)$ coprime frequencies have equal absolute value. Parseval gives a squared sum over all frequencies of $d_t phi(d_t)$ before division by $phi(d_t)^2$.

To use (G), expand the inverse phase on units modulo $d_t$ in multiplicative characters. Each coefficient has magnitude at most one, so the sum of their absolute values is at most $d_t$. After lifting to $lcm(M,W)$ this gives a uniform prime-counting error $bigO(d_t sqrt(X) log^2(M W X))$ on $(2X,5X]$.

#pagebreak()
= The exceptional subgroup is small

#boxnote[
 Let $cal(K)$ be the subgroup generated by all exceptional characters. Then $g=abs(cal(K))=Y^(o(1))$. This permits imposing its constraints during the choice of the core.
]

*First control the orders.* For a character with $d_t>Y^(0.005)$ or $ord chi>Y^(0.01)$, take $J_1=floor(Y^(0.002))$. On the arc $norm(xi_q)<Y^(-0.02)$ the result is
$ abs(sum_(j=0)^(J_1-1) e(j xi_q))^2 >= J_1^2/2 $
for large $Y$. Sum this nonnegative square over *all* primes $2X<q<=5X$. An off-diagonal term corresponds to a nonzero difference $i$ with $abs(i)<J_1$. When $d_t>Y^(0.005)$ its additive conductor $d=d_t/gcd(i,d_t)$ exceeds $Y^(0.003)$. The Gauss bound on the preceding page gives a principal coefficient $bigO(Y^(-0.001))$ since $d/phi(d)<=tau(d)=O(d^(0.1))$, with $tau$ the divisor function. When $d_t<=Y^(0.005)$ but $ord chi>Y^(0.01)$, the order of $chi^i$ exceeds $Y^(0.008)$, so it cannot factor through $d<=d_t$. Its main term is then zero.

Applying (G) termwise, including the diagonal separately, bounds the number of primes in the arc by
$ bigO((1/J_1+Y^(-0.001)) X/(log X)+Y^T sqrt(X)log^2(M W X))=o(abs(cal(A))). $
Hence the mean squared distance on $cal(A)$ is at least $Y^(-0.04)/2$, ruling out exceptionality. Every exceptional character consequently has order at most $8Y^(0.015)$, so it equals one on $v(q)$ for all but at most a proportion $64Y^(-0.07)$ of $cal(A)$.

*Then control the subgroup.* Suppose $g>=Y^rho$ along a subsequence for fixed $0<rho<0.01$. Add exceptional generators that strictly enlarge the subgroup until its order $n$ first reaches $Y^rho$. Then $n<=8Y^(rho+0.015)$ and only $O(log Y)$ generators were needed. The common kernel contains the columns of all but $o(abs(cal(A)))$ primes of $cal(A)$.

Let $E$ be the order of this subgroup’s additive projection modulo $W$. For uniform units $u$ modulo $lcm(M,W)$ let $delta$ be the fraction for which $v(u)$ lies in the common kernel. Among elements with additive component zero there are at least $n/(8E)$ distinct multiplicative characters. Their conditions are inconsistent or prescribe a single coset of the annihilator. Thus $delta<=8E/n$. Averaging the Gauss bound over the subgroup gives
$ delta <= 1/E sum_(d divides E) sqrt(d) <= tau(E)/sqrt(E), $
since exactly $(n/E)phi(d)$ characters have additive conductor $d$. Splitting at $E=sqrt(n)$ gives $delta=O(n^(-1/5))$. By (G) and the same character expansion, the number of primes in $(2X,5X]$ in this kernel is
$ bigO(n^(-1/5) X/(log X)+n sqrt(X)log^2(M W X))=o(abs(cal(A))), $
a contradiction. This argument does not assume uniform distribution inside $cal(A)$.

#pagebreak()
= A normal set of ordinary primes

A set is normal if no member divides another member minus one. The construction requires normal primes between $Y^a$ and $2Y$, all congruent to one modulo $h$. Fix $a,c$. The construction below approaches the desired mass subject to the exceptional constraints.

*The blocks.* Choose an odd integer $J$ so large that
$ sum_(i>J) (2(m+1))^i/(i!) < 1/2 exp(-4(m+1)). $
Suppose a previous set $S$ has mass at most $m+1$, all its primes tend uniformly to infinity and are at most $Z^(1/(4J))$. Count primes through $x>=Z$ in the class one modulo $h$ avoiding the class one at each $p in S$. Inclusion-exclusion through odd degree $J$ gives a lower bound with main term at least
$ c_0 li(x), quad c_0=exp(-4(m+1))/(2 phi(h)). $
Indeed the coefficient times $phi(h)$ truncates $product_(p in S)(1-1/(p-1))$, which is at least $exp(-4(m+1))$ since $sum 1/(p-1)<=2(m+1)$. The omitted absolute tail is bounded by the series above. The moduli in the truncation are $h d$ with distinct $d<=Z^(1/4)$. By (G) and orthogonality the summed error is $bigO(x^(3/4)log^2(x))$. The argument also applies on $(Z,2Z]$ with main integral $li(2Z)-li(Z)$.

Partial summation therefore gives reciprocal mass at least $c_0 log 2+o(1)$ in $(Z,Z^2]$. The integral of the lower count against $d x/x^2$ gives the stated term, and the discarded endpoint is at most $pi(Z)/Z=o(1)$. Join two available primes $p<q$ when $p divides q-1$. Each vertex has at most one smaller neighbor since two would have product greater than $Z^2$. This is a forest, so one color class has at least half the mass.

Take a fixed number of such blocks, each contributing at least $frac(c_0 log 2,4)$ while the hypotheses apply, sufficient to exceed $m+1$ in total. Set $Z_i=Y^(a_i)$ with $a_(i+1)=8J a_i$, and the last exponent $1/(8J)$. This fixes $a=a_1$. The last interval $(Y,2Y]$ has at least $c_1 Y/(log Y)$ admissible primes for a fixed $c_1>0$, and no internal conflict. Take $0<eta<c_1/100$ and $c=eta/2$. These choices precede $s,r,C$.

*Restrictions from the characters.* For each element of $cal(K)$ whose multiplicative conductor contains a prime $ell>Y^(a/2)$, choose one such $ell$. Exclude both $p=ell$ and $p equiv 1 mod ell$ for the core. This costs at most $bigO(g(x Y^(-a/2)+1))$ candidates up to $x>=Y^a$, negligible in the estimates above. None of the chosen divisors occurs in a smooth pool shift.

Let $cal(K)_0$ consist of the elements left with multiplicative conductor supported on primes at most $Y^(a/2)$. Their additive conductors divide a common integer $E_0<=g$. Evaluate each of them at every core candidate using its reduced conductors, giving a label $lambda(p)$ in the dual of $cal(K)_0$. No inversion modulo $M$ is needed. Each label is the restriction to $cal(K)_0$ of the evaluation map $gamma mapsto chi(p)e(t p^(-1)/W+b/8)$, with each fraction $t/W$ reduced before inversion and the inducing primitive character used at $p$. The label products encode both sums and products.

Use equal-label packets of size $g$ in each forest color class. They have trivial total label and leave at most $g^2$ unused primes per block. Stop just before crossing $m-eta/(log Y)$ in mass, with error at most $g Y^(-a)$.

#pagebreak()
= Tuning the mass without changing the labels

In the interval $(Y,2Y]$ reserve $m+1$ primes of label $lambda(1)$, each one modulo $V$. For each maximal prime power $ell^v$ in $U$ also reserve $g$ primes of that label, each one modulo $ell^(v D)$. Here $lambda(1)$ is evaluation at $(1,1,1)$, possibly nontrivial. These primes ensure that $B$ divides the lcm of the selected shifts.

*Availability.* For each required modulus $w$ take $b_0=lcm(h,E_0,w)<=Y^(0.004+o(1))$. Impose the class one modulo $b_0$ and the common kernel of the multiplicative components of $cal(K)_0$. The combined subgroup has density at least $1/(g phi(b_0))$ on units modulo the lcm of $b_0$ and these conductors. Its modulus has logarithm $bigO(Y^(a/2) log Y)$ and is coprime to earlier core primes. In the preceding inclusion-exclusion, each subset product $d$ simply divides the density by $phi(d)$ by CRT. The error per term is $bigO(Y^(1/2+a) log^2 Y)$ by (G), since a subgroup indicator is an average of characters. There are at most $Y^(1/4)$ terms. As $a<=1/8$, the total error is $o(Y/(g b_0 log Y))$. The additional excluded primes exceed $Y^(a/2)$ and are coprime to $b_0$, so within the required class they cost $bigO(g(Y^(1-a/2)/b_0+1))$, also negligible. All $Y^(o(1))$ reserves can be taken distinct.

*Mass adjustments.* Set $tau=1/(20 dot 3^r)$, $alpha_i=3^(i-1)tau$ and $beta_i=2alpha_i$. For each $1<=j<=r$ take a disjoint group of $floor(eta Y/(10r log Y))$ available primes. In group $j$ build $≫ Y/(log Y)$ disjoint tuples
$ brace.l x+sum_(i in I) d_i : I subset.eq {1,dots,j} brace.r, quad
 Y^(alpha_i)<=d_i<=Y^(beta_i). $
Starting with singletons, at level $i$ group tuples by their ordered earlier steps and put their bases $x$ into intervals of length $Y^(beta_i)$. At level one group by label as well. Greedily match bases at distance at least $Y^(alpha_i)$ within each interval, taking that distance as the new step. Unpaired bases have smaller diameter. Thus the loss at level $i$ is at most
$ bigO(g Y^(sum_(t<i) beta_t+1-beta_i+alpha_i))=bigO(g Y^(1-tau))=o(Y/(log Y)). $
The even and odd subsets in a tuple have the same label product. This holds at level one by construction and is preserved by pairing because the two parities interchange in the translated copy. Group tuples by this product in packets of $g$, dropping at most $g^2$ leftovers. Every packet has trivial label regardless of which side of each tuple is taken. Taking the parity of the subset size specifies the two sides. By iterated integration of the reciprocal function their positive mass difference is
$ integral_0^(d_1) dots integral_0^(d_j) frac(j!, (x+t_1+dots+t_j)^(j+1)) dif t_1 dots dif t_j. $
This lies between fixed positive multiples of $Y^(-j-1+sum_(i<=j) alpha_i)$ and $Y^(-j-1+sum_(i<=j) beta_i)$ because every argument of the integrand lies in $(Y,2Y]$.

Start with lower choices, at total cost at most $eta/(10 log Y)$. Use other primes in equal-label packets up to $m+Y^(-r)$, leaving gap at most $g/Y$. The supply suffices by the choice of $eta$. Then switch tuples greedily from group one through $r$. The total available increase in group $j$ is $≫ Y^(-j+sum_(i<=j) alpha_i)/(log Y)$, exceeding the preceding largest step because $sum_(i<=j)alpha_i > sum_(i<j)beta_i$. At each level stop just before overshooting, so the remaining gap is bounded by the biggest step at that level. The final gap is $bigO(Y^(-r-1+sum_(i<=r)beta_i))=o(Y^(-r))$, since $sum_(i<=r)beta_i<1/20$.

#pagebreak()
= One target for the same support

Let $P_0$ denote the selected ordinary primes and $N_0$ their product. Since the mass added in the last interval exceeds $c/(log Y)$, the result is
$ abs(P_0)>=c Y/(log Y), quad sum_(p in P_0)1/p=m+Y^(-r)+o(Y^(-r)), quad
 product_(p in P_0) lambda(p)=lambda(1)^(m+1). $
Put $L_0=lcm_(p in P_0 union cal(Q))(p-1)$. Normality gives $gcd(N_0,L_0)=1$ and $N_0 L_0 divides M$. Use the smaller group
$ G=(ZZ slash (N_0 L_0))^times times ZZ slash W times ZZ slash 8, quad log abs(G)<=(2+o(1))Y. $
Characters pull back to $G_*$ by reduction. For nonzero residues $w_p$ modulo $p$ set by CRT
$ u equiv N_0^(-1) mod L_0, quad u equiv w_p (N_0/p)^(-1) mod p quad (p in P_0). $
The correction target is the single group element
$ z=lr((u, m+1-sum_(p in P_0) p^(-1) mod W, m+1-abs(P_0) mod 8)). $
The primes dividing $W$ lie below the core. If the selected correction primes have column product $z$, then their numerical product times $N_0$ is one modulo $L_0$. At each core prime $p$ its cofactor has the prescribed residue $w_p$. In particular $w_p=1$ enforces the Giuga congruence there.

*Compatibility.* Let $cal(D)$ be the subgroup generated by the exceptional characters of $G$, so $n_0=abs(cal(D)) divides g$. Its pullback is in $cal(K)_0$. Indeed any multiplicative conductor with a large prime factor would have placed one such prime on the excluded list in Section 4. That prime cannot divide $N_0 L_0$. Hence each such character’s multiplicative component factors through $L_0$ and ignores the $w_p$. Its value at $z$ is one by the label identity above.

*Sampling without replacement.* Partition $cal(C)$ by the character of $cal(D)$ given by evaluation on $v(q)$. Choose a largest class $cal(C)'$ of size $K' >=abs(cal(C))/n_0=Y^(C-o(1))$. Take a uniformly random subset of $cal(C)'$ of size $l=g ceil((20Y)/(s g log Y))$.
Its column product $Z_2$ gives value one on every character of $cal(D)$ since all labels agree and $n_0 divides l$.

For $gamma in hat(G)$ write $f(gamma)=sum_(q in cal(C)') gamma(v(q))/K'$. For $abs(f(gamma))<=Y^(-s)$  $abs(bold(E) gamma(Z_2)) <= exp(-20Y+o(Y))$.
Indeed, the expectation is the coefficient of $z^l$ in $product_(q in cal(C)')(1+z gamma(v(q)))$ divided by $binom(K',l)$. On $abs(z)=l Y^s/K'$ the product has magnitude at most
$ exp(l Y^s abs(f(gamma))+l^2 Y^(2s)/(2K'))<=exp(l+o(1)), $
by $abs(1+w)^2<=exp(2 ℜ w+abs(w)^2)$. Cauchy’s coefficient bound and $binom(K',l)>=(K'/l)^l$ give the claim since $s l log Y>=20Y$ and $l=o(Y)$.

#pagebreak()
= The remaining characters and completion

*Almost orthogonality.* At most $Y^(2s+T+o(1))$ characters have $abs(f(gamma))>Y^(-s)$. To prove this, fix their additive and count components. Write $J_X$ for the number of all primes in $(2X,5X]$. On this full index set, the vectors $w_chi(q)=chi(q)/sqrt(J_X)$ have norm one and absolute pairwise inner products at most
$ rho = O(frac(sqrt(X)log^2(M X),J_X))=Y^(-C/2+2+o(1)) $
by (G) applied to the quotient of distinct characters. Consider the unit vector supported on $cal(C)'$ whose coordinates are the conjugate of the fixed phase divided by $sqrt(K')$. Its absolute inner product with $w_chi$ is $sqrt(K'/J_X)abs(f(gamma))$. For $u$ large coefficients the Gram matrix has norm at most $1+(u-1)rho$ by its absolute row sums. Applying the matrix with these vectors as rows to the test vector thus gives
$ u(K'/J_X)Y^(-2s)<=1+(u-1)rho. $
Since $rho=o((K'/J_X)Y^(-2s))$, it follows that $u<=Y^(2s+o(1))$. There are $8W<=8Y^T$ choices of the fixed components. This estimate is uniform in the previously chosen class $cal(C)'$.

*The other sample.* On $cal(A)$ select primes independently with probability $theta=Y^(1/2)/abs(cal(A))$ and condition on choosing at most $2Y^(1/2)$ primes. Let $Z_1$ be their column product, independent of $Z_2$. The discarded probability is $O(exp(-c_2 Y^(1/2)))$ for a fixed $c_2>0$ by a binomial tail bound. Before conditioning, each character outside $cal(D)$ has expectation on $Z_1$ of magnitude at most $exp(-4Y^(0.40))$, by the mean-square threshold and
$ abs(1-theta+theta e(t))<=exp(-8theta(1-theta)norm(t)^2). $
Conditioning changes this expectation by at most twice the tail probability.

The probability that all characters in $cal(D)$ take value one is at least $exp(-O(g^4))$. Before conditioning, partition $cal(A)$ by their labels, at most $g$ classes, and require every count to be divisible by $n_0$. With class mean at most $n_0^3$, the probability of zero is at least $exp(-2n_0^3)$. For larger means, Fourier inversion modulo $n_0$ gives probability at least $1/(2n_0)$ since each nonconstant coefficient has magnitude at most $exp(-4n_0)$. Independence across classes gives the bound, which survives conditioning since $g=Y^(o(1))$.

*Fourier inversion.* In $abs(G)bb(P)(Z_1 Z_2=z)$, the subgroup $cal(D)$ contributes at least $n_0 exp(-O(g^4))$ by orthogonality and compatibility. The remaining characters contribute in absolute value at most
$ Y^(2s+T+o(1)) exp(-Y^(0.40)) + abs(G)exp(-20Y+o(Y)), $
which is smaller. Thus one selection hits the target. With $w_p=1$ its product times $N_0$ is squarefree and meets every shifted row, hence is Carmichael by Korselt’s criterion. Only correction primes can fail a weak row. Their number is at most $l+2Y^(1/2)<=21Y/(s log Y)<epsilon abs(P_0)$ and their mass is $O(Y^(1-C))=o(k^(-A))$. Finally $mu-m ∼ Y^(-r)$ and $c Y/(log Y)<=k=O(Y)$ give the strict bounds and the assertions on $B$. #h(1fr) □
