#set document(title: "An alternative bound using a four-prime transition", date: none)
#let ink = rgb("#142c37")
#let teal = rgb("#30465c")
#let pale = rgb("#f3f5f7")
#let label(body) = text(font: "Helvetica Neue", weight: "bold", size: 9pt, tracking: .6pt, fill: teal, body)
#set page(paper: "us-letter", margin: (x: 0.98in, top: 0.93in, bottom: 0.93in),
  header: [#label[NUMBER THEORY] #h(1fr) #label[AGOH–GIUGA #h(4pt) / #h(4pt) SECOND METHOD]],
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
#eyebrow[ALTERNATIVE PROOF  /  28 DECEMBER 2026]
#text(size:24pt,weight:"bold",tracking:-.4pt,hyphenate:false)[An alternative bound using a \ four-prime transition]
#v(7pt)
Let $f(n)=sum_(p divides n) 1/p$, with each prime divisor counted once. Let $H(x,B)$ count integers $2<=n<=x$ for which $abs(f(n)-a)<=B/n$ for some positive integer $a$. Use natural logarithms throughout and put $L=log x$, $r=log L$.
#theorem[
*Theorem 1.* As $x$ tends to infinity, uniformly for all real $B>=1$,
$ H(x,B)<= B sqrt(x) exp(-frac(3r^2,2 log 7)+O(r log r)). $ <main>
This allows repeated prime factors and every positive index $a$.
]
For $B=sqrt(x)$ the proportion of integers in this set decays faster than every fixed negative power of $log x$. Requiring a positive integer matters. With $a=0$ allowed, every prime would qualify at $B=1$.

#sub[Two applications to Giuga’s question]
The composite integers with $p^2 divides n-epsilon p$ at every $p divides n$, for a fixed sign $epsilon=plus.minus 1$, all contribute to $H(x,1)$. This gives a saving beyond all powers of $log x$ over the square-root estimate. The positive sign includes every composite solution to Giuga’s power-sum congruence.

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

If $k>r^2$ then some $b in {d,e}$ has at least $l=floor(r^2/2)$ distinct primes. By $k<=L/log 2$ both divisors are at most $D_0=3L sqrt(x)$ and at least $sqrt(x/2)/(3L)$. Counting multiples of products of $l$ distinct primes bounds the possible $b$ by
$ D_0 frac((sum_(p<=D_0) 1/p)^l,l!) <= D_0 (2 exp(1)r/l)^l. $
With $O(L^2)$ choices of $n$ per $b$ this is $sqrt(x) exp(-Omega(r^2 log r))$, negligible for @main. From now on $k<=r^2$ and
$ frac(sqrt(x/2),2r^2) <= d,e <= D=2r^2 sqrt(x). $ <bounds>
#note[The error $t$ is held fixed only for this count. The reduction on page 12 will sum over the admissible errors and remove the assumptions in @fixed.]
#pagebreak()
#chapter[If a subproduct is close to the midpoint]
For the next part write $w_0=r^3$ and $U=r^10$. Suppose some nonempty product $C$ of prime factors of $n$ satisfies
$ u>=U, quad abs(log C-T)<=u/2-w_0, quad u=min_(p divides C) log p. $ <mid>
The condition allows $C$ on either side of $sqrt(n)$. Put $h=floor(u)$ and $j=floor(log C-T_0)$. Then $abs(j)<=h/2-w_0+3$.

#sub[Recovering a missing divisor]
All prime factors below $exp(u)$ form an ascending prefix disjoint from $C$. By @prefix its log product is at least $u-W$. Using the divisor gaps, choose from this prefix a divisor $B_1$ with
$ h/2-w_0/4-W<=log B_1<=h/2-w_0/4. $
Write $n=A B_1 C$. Given $A,a,h$, the divisor $B_1$ is uniquely determined whenever it exists. Indeed
$ abs(f(B_1)-(a-f(A)))<= (k+1) exp(-h). $
For squarefree $b$, the reduced denominator of $f(b)$ is exactly $b$, since $b f(b)$ reduces to $b/p != 0 mod p$ at each prime $p divides b$. This holds for $b=1$ as well. Hence distinct possible $B_1$ give fractions separated by at least $exp(-h+w_0/2)$, more than twice the error.

#sub[Counting from either side]
For fixed $a,h,j$, the number of possibilities for $A$ is at most
$ exp(T_0-j-h/2+w_0/4+W). $
Once $A B_1$ is known the fixed square modulus gives at most $1+x/(A B_1)^2 ≪ 1+exp(2j)$ possibilities for $n$, as $n>x/2$ and $C<exp(T_0+j+1)$. Multiplication gives a count bounded by
$ ≪ sqrt(x) exp(abs(j)-h/2+w_0/4+W) ≪ sqrt(x) exp(-3w_0/4+W). $
There are $O(r^2 L^2)$ choices of the three integer parameters. Even after summing them the contribution is negligible.
#note[What remains is a restriction on every subset of the same prime factors. No nonempty subproduct with least prime log $u>=U$ can come within $u/2-w_0$ of the midpoint $T$ on the logarithmic scale.]
#pagebreak()

#chapter[What a missed midpoint forces]
Assume now that no $C$ satisfies @mid. The largest prime must be accepted. Otherwise its log is in $(T,T+W/2]$ by @prefix, which would give @mid. Group consecutive skips of the greedy procedure into maximal runs.

Let $B_0=log e$, and $B_i$ be the sum of the logs of primes still to be skipped after run $i$. Retain the initial runs with $B_(i-1)>=r^20$. For each such run write $u_i$ for its first skipped log, $s_i$ for the immediately preceding accepted log, $c_i$ for the number of skips, and $H_i$ for the residual while skipping. Thus $u_i>=B_(i-1)/k>=r^18$.

#sub[A narrow range for each skipped prime]
Apply the failure of @mid to the product of accepted primes thus far and then to that product times the first skipped prime. This gives
$ s_i/2-w_0<H_i<u_i/2+w_0. $ <residual>
Every other skipped log in the run is greater than $H_i$ and thus exceeds $U$. Using that prime in place of the first gives the same upper estimate with its own log. Consequently $u_i<=s_i<=u_i+4w_0$, and every skipped log lies between $u_i-4w_0$ and $u_i$.

By @prefix at the last skip, what remains has total log at least $u_i-4w_0-W$. At most $H_i$ of that will be accepted. In particular
$ B_i>=u_i/2-6w_0, quad B_(i-1)=B_i+c_i u_i+O(c_i w_0). $
Take all skipped primes through run $i$ together with the prime of log $s_i$. This subset has minimum log $u_i+O(w_0)$ and log product $T-B_i+u_i+O(w_0)$ by @greedy. Failure of @mid leaves only two cases.
#theorem[
 *Case I* has $abs(B_i-u_i/2)<=10w_0$. #h(8pt) *Case II* has $B_i>=3u_i/2-10w_0$.
]
In fact $H_i=u_i/2+O(w_0)$. For $i>=2$ the accepted log sum between runs is $H_(i-1)-H_i>=s_i$. Use
$ u_(i-1)>=3u_i-O(w_0). $ <ratio>
#pagebreak()
#chapter[Two consecutive runs of case I]
Suppose both runs $i-1,i$ are case I. Write $u=u_i$, $u_*=u_(i-1)$ and $c=c_i$. The two expressions for $B_(i-1)$ give $u_*=(2c+1)u+O((c+1)w_0)$. In this section $c$ is 1 or 2. The newly accepted logs total $c u+O(w_0)$ and the last is $u+O(w_0)$. There must be exactly $c$ of them, each $u+O(w_0)$.

Write $R,D$ for the products still to be processed just after the earlier and later runs. For each, the remaining accepted mass is the corresponding residual up to $W$, and the remaining skipped mass is given by case I. Thus $log R=u_*+O(w_0)$ and $log D=u+O(w_0)$. The quotient $R/D$ is a product of $2c$ primes of logs $u+O(w_0)$. By @prefix the integers
$ b=R(a-f(R)), quad h=D(a-f(D)) $ <charges>
are positive and at most $exp(O(w_0))$. Take $l=floor(u)$ and fix $a,h,b$.

#sub[Reconstructing two or four prime factors]
For $c=1$, write $R=D p q$. Thus $(h p-D)(h q-D)=D^2+h b$ by @charges, with positive factors. For each $D$ this gives at most $exp(o(l))$ pairs. Indeed, for any $delta>0$ the divisor count of $m$ is $O_delta(m^delta)$, by using $j+1<=p^(delta j)$ for $p>=2^(1/delta)$ and bounding the finitely many smaller-prime ratios. Hence there are at most $exp(l+o(l))$ choices for $R$.

For $c=2$ the number of possible $D$ is at most $exp(l/2+O(w_0))$. Choose $d_0 divides D$ between $sqrt(D)/(k+1)$ and $sqrt(D)$ by the divisor gaps. Each $p divides d_0$ gives $D equiv -h p mod p^2$, fixing $D$ modulo $d_0^2>=exp(l-O(w_0))$. This leaves at most $exp(O(w_0))$ choices per $d_0$.

Write $R=D p x_1 x_2 x_3$ and choose $p$ at cost $exp(l+O(w_0))$. With $Q=D p$, $A=h p-D$, $A=Q(a-f(Q))>0$ and $gcd(A,Q)=1$ by the reduced denominator property. @charges gives
$ A x_1 x_2 x_3-Q(x_1 x_2+x_2 x_3+x_3 x_1)=b. $ <cubic>
#pagebreak()
#chapter[A cubic equation on a surface of degree six]
#theorem[
 *Lemma.* Let $A,Q,b$ be positive integers with $gcd(A,Q)=1$. For $1<=x_i<=P$, the number of ordered integer triples satisfying @cubic is at most
 $ O(V^(1/2+1/sqrt(6)) (log V)^C), quad V=3+P+P^3/Q, $ <triple>
 with absolute constants. Primality of the three coordinates is unnecessary.
]
Choose $0<=C_0<Q$ satisfying $A C_0 equiv b mod Q$, and set $D_0=(A C_0-b)/Q$. Put $C(J)=C_0+Q J$, $D(J)=D_0+A J$. For a solution, the product and second elementary symmetric function are $C(J)$ and $D(J)$ for a common integer $0<=J<=P^3/Q$. Take $X=x_1-x_3$, $Y=x_2-x_3$, $Z=x_3$. The projected point $(X,Y,J)$ gives a common root in $Z$ of
$ U &= 3Z^2+2(X+Y)Z+X Y-D(J), \
 F &= Z(Z+X)(Z+Y)-C(J). $ <curves>
There are at most two lifts to triples. Before substitution of $C,D$, the resultant $G=res_Z(U,F)$ is homogeneous of weight six for weights $1,1,3,2$ on $X,Y,C,D$. This follows by scaling the roots of the monic cubic. Its ordinary leading part after substitution comes from $C=D=0$. Up to sign this is $X^2Y^2(X-Y)^2$, by taking the product of the cubic derivative at the roots.

#sub[Why the degree survives projection]
Over $CC$ the locus of @curves is isomorphic to @cubic because the product recovers $J$. The cubic is irreducible, being linear in $x_3$ with coprime coefficients $A x_1 x_2-Q(x_1+x_2)$ and $-Q x_1 x_2-b$. Indeed the latter is irreducible and does not divide the former. The projected image is exactly $G=0$ since both leading coefficients in $Z$ are constant and nonzero. Thus its zero set is irreducible.

Write $S=x_1+x_2+x_3$. At a generic point on the cubic, $S!=0$, $9D!=2S^2$ and $A D!=2Q S$, since each equality would impose a nonzero polynomial of degree at most two. A second lift would translate all coordinates by $h!=0$, requiring $2S+3h=0$ and $D+S h+h^2=0$, hence $9D=2S^2$.
#pagebreak()
#chapter[Exceptional lines and the point estimate]
At the generic point $U_Z=2S!=0$. Vary $J$ with $X,Y$ fixed. On the local branch $U=0$ the derivatives of $Z$ and $F$ are $A/(2S)$ and $A D/(2S)-Q!=0$. The other root of $U$ gives a nonzero value of $F$. Their product times a nonzero constant is $G$, so $G$ has a simple zero. Its primitive part is therefore absolutely irreducible of degree six.

#sub[Each real line contributes at most two points]
On a real affine line in $G=0$, write $X,Y,J$ as affine functions of a parameter. Two common roots require $9D=2S^2$, hence $2(X^2-X Y+Y^2)=3D(J)$ by expanding $S^2$. This happens at most twice. The quadratic form is positive definite, so an identity would force $X,Y$ and then $J$ to be constant.

The unique generic common root belongs to the real rational function field by separability. Since it satisfies the monic equation $U/3=0$, it is a polynomial. Comparison of degrees gives degree at most one. The resulting affine lift cannot have a point with all three coordinates positive. Otherwise no factor vanishes identically, and their product $C(J)$ of degree at most one permits just one coordinate to vary. The two constants $v,z$ then obey $Q v z=-b$, impossible. Only the two exceptional parameters remain. A nonreal line has at most one real point.

#sub[Counting the other components]
#link("https://rcluckers.perso.math.cnrs.fr/prints/Cast-Cl-Ditt-Nguy.pdf#page=18")[Castryck, Cluckers, Dittmann and Nguyen, Proposition 4.2.1] supplies an auxiliary polynomial of degree $M ≪ V^(1/sqrt(6))log V$ vanishing on the integral points in the box and coprime to $G$. This uses dimension two and degree six. The height factor is bounded since a logarithm divided by a fixed positive power is bounded on $[1,infinity)$. No irreducibility of the leading form is required.

By Bézout the curves in the intersection have total degree at most $6M$. For each complex component of degree $d>=2$, #link("https://arxiv.org/pdf/2302.04209v2#page=7")[Binyamini, Cluckers and Novikov, Theorem 2 (27)] gives $O(d^2 V^(1/d)(log V)^C)$ integer points. For $d<=log V$ use $d^2<=d log V$ and $V^(1/d)<=sqrt(V)$. For larger $d$, sum the squares to at most $(6M)^2$ and use $V^(1/d)<=eu$. As $2/sqrt(6)<1/2+1/sqrt(6)$ this proves @triple, allowing two lifts. #h(1fr) $square$
#pagebreak()

#chapter[Using the four-prime estimate]
For $c=2$ on page 6, $Q=exp(2l+O(w_0))$ and $P=exp(l+O(w_0))$, so the lemma gives at most $exp((1/2+1/sqrt(6))l+O(w_0))$ possible triples. Along with $D,p$ and the choices for $a,h,b$, the cost of specifying $R$ is at most
$ exp((2+1/sqrt(6))l+O(w_0)). $
Let $A_0$ be the product of all accepted primes up through the earlier run. Its log is $T-(2c+1)u/2+O(w_0)$, and $A_0 R divides n$. Thus $log(A_0 R)=T+(2c+1)u/2+O(w_0)>T_0$, so the square modulus determines at most one $n$.

#align(center)[#gridtab(columns:(auto,auto,auto),align:(center,center,center),
 [*Skips*],[*Log cost of $R$*],[*Log cost of $A_0$*],
 [$c=1$],[$l+o(l)$],[$T_0-3l/2+O(w_0)$],
 [$c=2$],[$(2+1/sqrt(6))l+O(w_0)$],[$T_0-5l/2+O(w_0)$])]
As $l>=r^18-1$, even summing over $O(L)$ possible $l$ the combined contribution is $≪sqrt(x) exp(-Omega(r^18))$. Assume every transition from I to I has $c_i>=3$.

#sub[Prime factors in narrow intervals]
Mark the specified positions within the skipped divisor $e$ in decreasing prime order. A mark gives an interval for its log using only the earlier primes of $e$ and a few integer parameters. In every run mark all skips except the first, since their logs differ from the first by at most $4w_0$. In I also mark the first skip. If earlier skipped logs sum to $E$, then
$ E+(c_i+1/2)u_i=T_0+O((c_i+1)w_0). $ <mark>
For II followed by I, $B_(i-1)>=3u_(i-1)/2-O(w_0)>=9u_i/2-O(w_0)$ gives $c_i>=4$. When $c_i=4$, the inequalities are equalities to $O(w_0)$, so $B_(i-1)=3u_(i-1)/2+O(w_0)$. Mark the first skip of the *preceding* run by @mark there, with $3/2$ in place of $1/2$. Its run is II, and only its immediate successor can supply this additional mark.
#pagebreak()
#chapter[How much the marks restrict the choices]
Let $N_0$ be the number of retained runs. Put $V_i=(2/5)B_i$ in I and $V_i=B_i-u_i/2$ in II. Thus $(2/5)B_i<=V_i<=B_i$. For $i>=2$ charge to the transition the marks in run $i$ and the additional mark in the preceding run precisely when indicated on page 9. Write $m_i$ for this count. In the table $c=c_i$. Its last column bounds $V_(i-1)/V_i$ up to a factor $1+O((c+1)w_0/u_i)$.
#align(center)[#gridtab(columns:(auto,auto,auto,auto),align:(left,center,center,center),
 [*Transition*],[*Skips*],[*Marks*],[*Ratio bound*],
 [I to I],[$c>=3$],[$c$],[$1+2c$],
 [I to II],[$c>=1$],[$c-1$],[$(2c+3)/5$],
 [II to II],[$1$],[$0$],[$1$],
 [II to II],[$2$],[$1$],[$3/2$],
 [II to II],[$c>=3$],[$c-1$],[$c$],
 [II to I],[$4$],[$5$],[$15$],
 [II to I],[$c>=5$],[$c$],[$5(c-1)$])]
Indeed, write $b=B_i/u_i$. For I to I the factors $2/5$ cancel. For I to II the ratio is $(2/5)(b+c)/(b-1/2)$ up to the indicated error, with $b>=3/2-O(w_0/u_i)$. From II, @ratio gives $V_(i-1)<=B_i+(c-3/2)u_i+O((c+1)w_0)$. Thus for II to II use $1+(c-1)/(b-1/2)$ with $b>=max(3/2,9/2-c)-O((c+1)w_0/u_i)$. For II to I use $V_i=u_i/5+O(w_0)$.

Set $kappa=(log 7)/3$. Each ratio bound in the table is at most $exp(kappa m_i)$. Cube both sides at the first $c$ of each row. The successive ratios in all unbounded rows are at most $3/2<7^(1/3)$. In particular
$ log(V_(i-1)/V_i)<=kappa m_i+O((c_i+1)w_0/u_i). $ <transition>
#note[The exact value at I to I with three skips is 7. Two skips would have required $5^3<=7^2$, which fails. This is where the estimate for four primes affects the final exponent.]
#pagebreak()
#chapter[Counting the skipped divisor]
Put $Phi(V)=frac(1,2) max(0,log(V/r^20))^2$ and $z'_i=max(0,log(V_(i-1)/r^20))$. By convexity as a function of $log V$,
$ Phi(V_(i-1))-Phi(V_i)<=z'_i log(V_(i-1)/V_i). $
Give each mark in its own run $i$ weight $z_i=log(B_(i-1)/r^20)$. Every mark charged to a transition into $i$ has weight at least $z'_i$, including the one in the previous run. Sum @transition with weights $z'_i$ over $2<=i<=N_0$. Since $u_i>=r^18$, $z'_i<=r$ and $sum_i(c_i+1)<=2r^2$, the errors sum to $o(1)$.

Thus $Phi(V_(N_0))=0$ as $B_(N_0)<r^20$. Also $B_0/B_1 ≪ k+1$ by the lower bound for the remaining mass on page 5, so $V_1 ≫ L/r^2$. In particular $N_0>=2$ eventually. Summing the drops in $Phi$ shows that the marks on $e$ have total weight at least
$ M=frac(r^2,2kappa)-O(r log r)=frac(3r^2,2log 7)-O(r log r). $ <mass>

#sub[Counting without a statistical independence assumption]
Fix the number of factors of $e$ and the number $l$ of marks. For each mark specify its position, relation type, run length, the position of a previous prime if needed, and $j=floor(log B_(i-1))$ in $[0,r]$. There are at most $O(r^7)$ possibilities per mark, since each position or length has at most $r^2$ choices.

A marked log is at least $exp(j)/(2r^2)$ in an interval of width $O(r^5)$ determined by the data and earlier primes. By @mertens the sum of eligible reciprocals in that slot is $≪ r^7 exp(-j) ≪ r^(-13)exp(-z')$ with $z'=j+1-20log r>=z_i$. First choose the unmarked primes as a set, with reciprocal weight at most $product_(p<=D)(1+1/p) ≪ L$. Put them in decreasing order in the remaining slots. Sum the marked primes successively using their uniform bounds. For the patterns of interest $sum z'>=M$, so the total weight is at most
$ O(r^2 L) exp(-M) sum_(l>=1)(C r^(-6))^l ≪ exp(-M+O(r)). $
By @bounds the number of $e$ is at most $D$ times this, and each gives $O(r^4)$ possible $n$. This proves the dyadic estimate for @fixed.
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
For larger terminal numbers use the dyadic estimate up to $x/(d s)$ at each possible nonzero error. All these intervals have upper endpoints $y$ with $log log y=r+O(1)$. Their square-root factors sum to $O(sqrt(x/(d s)))$. The cost beyond the right side of @main is bounded by an absolute constant from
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
