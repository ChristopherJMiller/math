#set document(title: "Prime factor bounds for the Agoh–Giuga conjecture", date: none)
#let ink = rgb("#142c37")
#let teal = rgb("#30465c")
#let pale = rgb("#f3f5f7")
#let label(body) = text(font: "Helvetica Neue", weight: "bold", size: 9pt, tracking: .6pt, fill: teal, body)
#set page(paper: "us-letter", margin: (x: 0.98in, top: 0.93in, bottom: 0.93in),
  header: [#label[NUMBER THEORY] #h(1fr) #label[AGOH–GIUGA #h(4pt) / #h(4pt) PREPRINT]],
  footer: [#line(length: 100%,stroke: (paint: teal, thickness: 0.5pt))
    #text(size: 8pt, fill: ink)[Generated primarily by Claude and ChatGPT #h(1fr) 28 Dec 2026 #h(1fr) Preprint #h(1fr) #context counter(page).display("1 / 1",both: true)]])
#set text(font: "Libertinus Serif", size: 11.25pt, fill: ink, lang: "en")
#set math.equation(numbering: "(1)")
#set par(justify: true, leading: .61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(above: 15pt, below: 8pt)[
  #text(font:"Helvetica Neue",weight:"bold",fill:teal,size:15pt)[#counter(heading).display() #it.body]]
#let theorem(body) = block(width:100%,fill:pale, inset:(x:14pt,y:12pt),stroke:(left:2pt+teal),body)
#let tab = table.with(stroke: (x,y) => (bottom: .3pt + rgb("#b7cecc")), inset: (x:8pt,y:6pt), fill: (_,y)=>if y==0 { pale })
#v(2pt)
#text(size: 23pt,weight:"bold", tracking:-.3pt,hyphenate:false)[Prime factor bounds for the\ Agoh–Giuga conjecture]
#v(5pt)
#theorem[
  *Theorem.* Let $N$ be an odd squarefree composite integer. Assume its prime divisors form a normal set, meaning that no member divides another member minus one. If $N/p equiv 1 mod p$ for every prime $p divides N$, then $N$ has at least *8,146 distinct prime factors*.
]

The proof rules out the case of exactly 8,138 factors after a preliminary count and congruence argument. Its main ingredient is a quantitative comparison with a set of 8,133 reference primes. Two finite optimizations limit how many reference primes may be absent. A continued fraction then controls every remaining large prime. At the final step, the reciprocal identity for $N$ gives a contradiction because $N$ equals the product of the selected primes. No bound on the largest prime is assumed.

= From the power sum to a prime count

Suppose a composite $N$ satisfies Giuga’s congruence
$ sum_(a=1)^(N-1) a^(N-1) equiv -1 mod N. $
For $p divides N$, append the zero term at $a=N$ and group the summands into $N/p$ blocks modulo $p$. By cyclicity of the nonzero residues, each block sums to $-1$ if $p-1 divides N-1$, and to zero otherwise. Thus $p-1 divides N-1$ and $N/p equiv 1 mod p$. The latter forces squarefreeness. The former forces normality and rules out even composites, since an odd prime divisor would require $N$ odd. The theorem therefore applies.

Write $P$ for the support of $N$, $k=abs(P)$, and $sigma(T)=sum_(p in T) 1/p$. The positive integer $N sigma(P)-1$ is divisible by every $p in P$. Hence
$ sigma(P)=m+1/N, quad m in ZZ_(>=1). $ <index>
The argument uses $m equiv k-1 mod 8$. Indeed, if $t$ factors are $3 mod 4$, multiplying the Legendre symbols $lr(( frac(N \/ p, p) ))=1$ and applying quadratic reciprocity gives $(-1)^binom(t,2)=1$. Thus $t equiv 0,1 mod 4$. Every odd number is its own inverse modulo eight, and @index gives $m equiv sum_(p in P) p-N mod 8$. Replacing one factor in this difference by its sign $plus.minus 1$ modulo four changes the result by a multiple of eight, since the product of the other factors is odd. Therefore
$ m equiv k-2t-(-1)^t equiv k-1 mod 8. $
#pagebreak()
= Two weighted searches on incompatible primes

Use the integer parameters
$ X=321000, quad S=10^15, quad Y=10^8. $
Join two odd primes $p<q<X$ by an edge when $p divides q-1$. A normal set meets this graph in an independent set. The graph has 27,686 vertices and 66,876 edges. Assign each vertex the nonnegative weight
$ w_p=ceil(S X/p)-S. $
Let $G$ be the particular maximum-weight independent set found by the traversal below. A second search subtracts $S/125$ from the weights of its members, clipping negative values to zero. The two exact maxima are

#align(center)[#tab(columns:(auto,auto),align:(left,right),
 [*Weight*],[*Maximum over independent sets*],
 [$w_p$],[$B=312865295150946759572$],
 [$max(0,w_p-(S/125) bold(1)_(p in G))$],[$B'=312800473570862887116$])]
The first search gives $abs(G)=8133$ and $max G=320953$. The algorithm does not require a unique optimum.

*Why the search is exhaustive.* At each step take the smallest remaining vertex. Omit a zero-weight vertex. If its weight is at least the total weight of its remaining neighbors, some optimum includes it. Starting from an optimum that omits it, remove the selected neighbors and insert the vertex. This preserves independence and cannot decrease weight. Otherwise branch on both possibilities, visiting omission first. Inclusion deletes all later neighbors. Keep the first maximizer in a tie. Induction proves the procedure computes the maximum. Each search makes 149 calls including its root. An exchange proves a fact about the maximum only. The unknown support need not follow the same decisions.

= Counting changes from the reference set

For $p>=X$ the score $X/p-1$ is nonpositive. Thus
$ X m-k < X sigma(P)-k <= B/S. $
This gives $k>=8135$, and $k>=329135$ if $m>=2$. Suppose henceforth that $k<8146$. Then $m=1$, and the congruence on page 1 forces *$k=8138$*.

Let $s=abs(G without P)$ and let $h$ count primes in $P$ above $Y$. Each such prime contributes at most $-L=-(1-X/Y)$ to the score. Consequently $X-k<B/S-h L$, which gives $h<=3$. The penalty that must be restored on $P$ in the second search is at most $(8133-s)/125$ after scaling. This gives
$ X-8138 < B'/S+(8133-s)/125-h L. $ <missing>
This gives four bounds on $s$, recorded on page 4.
#pagebreak()
= A separation bound from one continued fraction

Define the reference product and its signed deficit by
$ g=product_(p in G) p, quad Delta=g(sigma(G)-1). $
The certificate computes $10^40721<g<10^40722$ and $-g<Delta<0$. The Euclidean algorithm on $(g,-Delta)$ takes 78,907 divisions. Its final gcd is one and its largest quotient is $A=548566$.

#theorem[
  *Separation lemma.* For all integers $0<Z<g$ and $b in ZZ$, with $C=10^7$,
  $ abs(Z Delta-b g) >= g/(C Z). $ <sep>
]
*Proof.* Write $alpha=-Delta/g$. If $2Z>g$, the integer on the left is nonzero by coprimality, so the assertion follows. Otherwise take the first simple continued-fraction convergent $a/d$ of $alpha$ with $d>=2Z$. Such a denominator exists because the final one is $g$. The denominator recurrence yields $d<2(A+1)Z$. Consecutive convergents bracket $alpha$ and have determinant of absolute value one. Thus $abs(d alpha-a)<=1/d$, including zero error at the last convergent.

Since $a/d$ is reduced and $d>Z$, the integer $Z a+b d$ is nonzero. Hence
$ 1<=abs(Z a+b d)<=Z/d+d abs(Z alpha+b). $
The first term on the right is at most $1/2$. This proves @sep since $4(A+1)<C$. #h(1fr) $square$

= Controlling the unbounded prime factors

Write $V$ for the product of the $s$ missing reference primes. Let $U$ be the product of the added primes in $P without G$ at most $Y$, and denote the rest by $q_1<dots.c<q_h$. Empty products equal one. For $0<=i<=h$ put
$ Z_i=V U product_(j=1)^i q_j, quad T_i=P without {q_(i+1),dots.c,q_h}. $
Every denominator in the difference $sigma(T_i)-sigma(G)$ divides $Z_i$. Thus there is an integer $a_i$ with
$ Z_i (sigma(T_i)-1)=Z_i Delta/g+a_i. $ <diff>
For $i<h$ the deficit $1-sigma(T_i)=sum_(j>i)1/q_j-1/N$ is positive and strictly less than $3/q_(i+1)$. If $Z_i<g$, then @sep and @diff give a lower bound of $1/(C Z_i^2)$ on this deficit. Therefore
$ q_(i+1)<3 C Z_i^2, quad Z_(i+1)<10^8 Z_i^3. $ <rec>
#pagebreak()
= Using the exact product

Let $s_*$ be the upper bound from @missing. Put $v=6s_*$ and $z_0=v+8(s_*+5-h)$. Then $V<=10^v$ and $Z_0<=10^(z_0)$, since the number of factors of $U$ is $s+5-h$. With the recurrence $z_(i+1)=3z_i+8$, @rec gives $Z_i<=10^(z_i)$. The table shows inductively that all exponents stay below 40,721, justifying each application of @sep.

#align(center)[#tab(columns:(auto,auto,auto,auto,auto),align:(right,right,right,left,right),
 [$h$],[$s_*$],[$v$],[$z_0,dots.c,z_h$],[$7+2v+z_h$],
 [0],[442],[2652],[6228],[11539],
 [1],[317],[1902],[4470, 13418],[17229],
 [2],[192],[1152],[2712, 8144, 24440],[26751],
 [3],[68],[408],[968, 2912, 8744, 26240],[27063])]
At the final step $T_h=P$. The identity $N=g Z_h/V^2$ is exact, since the missing primes occur in both $g$ and $Z_h$. By @index and @diff,
$ Z_h Delta+g a_h=g Z_h/N=V^2. $
One last use of @sep now gives the contradiction
$ 10^40721 < g <= C Z_h V^2 <= 10^27063. $
This proves the theorem. #h(1fr) $square$

#v(6pt)
#label[VERIFICATION AND LIMITS]\
The accompanying #raw("checks/factor_certificate.py") reconstructs both maxima, the reference product, the continued fraction and the exponent table using integer arithmetic. A second implementation reproduced the inputs. Lean 4.28.0 checked the complete bound in #raw("lean/Count8146.lean") for Giuga’s power sum and Agoh’s Bernoulli congruence. It verifies the numerical inequalities in the kernel using eleven branches and the penalized weight alone. This also suffices for the initial count because $B'/S+8133/125<X-8134$. The conjecture remains unresolved for larger admissible counts.

#v(6pt)
#label[RELATED WORK]\
The proof draws on the weighted prime graph of #link("https://mathdiscoveries.org/results/giuga")[T. B. Hughes, _How Many Prime Factors Could a Counterexample to Giuga’s Conjecture Have?_, ed. 7 (2026)], and the comparison with a reference product in #link("https://arxiv.org/abs/2612.08266v1")[J. M. Grau and R. Sánchez Galán, _Size and counting bounds for Giuga’s primality conjecture_, Proposition S6, arXiv:2612.08266v1]. The numerical bounds in those works are unnecessary for the proof here.

#pagebreak()
#text(size:22pt, weight:"bold",hyphenate:false)[375 primes in the Carmichael exponent]
#v(5pt)
#theorem[
  *Theorem.* Suppose $R$ consists of at most 374 primes and contains 2. Let $P$ be any finite set of odd primes outside $R$ such that all prime divisors of $q-1$ belong to $R$ for each $q in P$. Then $sigma(P)<=1$.
]

For a composite solution $N$ take $P$ to be its prime divisors and $R$ the prime divisors of $Lambda=op("lcm")_(p divides N) (p-1)=lambda(N)$. Normality gives $P ∩ R=emptyset$, while @index gives $sigma(P)>1$. Since $Lambda divides N-1$, the theorem yields
$ omega(N-1)>=omega(lambda(N))>=375. $
Here $omega$ counts distinct prime factors. Theorem 5 of #link("https://arxiv.org/abs/2612.08266v1")[Grau and Sánchez Galán] gives 151. The calculation below covers unbounded prime sizes by a convergent series.

= Assigning a parent to each prime

Put $U=60000$, $M=3 dot 5 dot 7 dot 13=1365$, $H=374$ and $S=10^15$. Build $G$ by scanning the primes from 5 through $U$, taking each prime compatible with the ones already chosen. Use the following order on primes up to $U$. Take them in increasing order with $G ∩ (313,3500]$ removed, then append the removed primes in decreasing order. Add all primes above $U$ in increasing order.

For each odd prime $q$ define its parent $r(q)$ to be the *last* prime divisor of $q-1$ in that order. The parent is always numerically smaller than $q$. Moving some primes to the end makes each a parent to many primes that must all be absent if the parent is present. This order only organizes the accounting. No candidate is required to contain $G$.

#block(fill:pale, inset:9pt,width:100%)[
  *Example.* The prime $213659$ has $213658=2 dot 317 dot 337$. The prime 337 is excluded from $G$ by 7. The prime 317 is moved to the end, so the parent is 317 even though 337 is larger.
]

= Parents above the cutoff

Write $y_r=1_(r in R)$. Choose $rho=j/10^6$ with $j=120,125,…,340$. Add the nonnegative expression $rho(H-sum_r y_r)$ to the reciprocal sum. If $r>U$ and $q in P$ has parent $r$, write $q=2 r t+1$, where all primes of $t$ belong to $R$. The sum assigned to that parent is at most
$ y_r/(2r) product_(s in R) s/(s-1) <= rho y_r. $
Indeed replacing $R$ by the first 374 primes bounds the product by $14.007$, using upward rounding at scale $S$ after each factor. Drop all these parents together with their deductions.
#pagebreak()
= Summing an infinite family by residues

At each node some small primes are tested for membership in $P$. Let $T$ be the ones known to belong. Fix $r<=U$ outside $T$, and let $cal(S)_r$ consist of 1 and all products of primes at or before $r$ in the specified order, excluding primes in $T$. For $q>U$ assigned to $r$, $q=2r t+1$ with $t in cal(S)_r$. If $r=2$, then $q-1$ is a power of 2 above $U$, so 4 divides it. Also $gcd(q,M)=1$. Thus the mass with this parent is at most $y_r A_r^((0))$ with
$ A_r^((0))=1/(2r) sum_(t in cal(S)_r, gcd(2r t+1,M)=1) 1/t . $
This series converges, since removing the residue condition gives a finite Euler product times $1/(2r)$.

To compute the bound, track the reciprocal mass of allowed $t$ in each of the 1,365 residue classes. Start with mass one at class 1. On inserting a prime $p$ in order, a mass $V_i$ at class $i$ contributes $V_i/p^e$ to class $i p^e mod M$ for every $e>=0$. The rule works even for $p divides M$. Skip primes of $T$, and insert $r$ itself before taking the indicated sum.

Use integer upper bounds at scale $S$. Start with the exponent-zero vector and repeatedly divide each entry of the preceding exponent vector by $p$, rounding upward. Assign each entry to its class by the indicated multiplication. When the vector has total $A<=2M$, all remaining powers have combined mass at most $A/(p-1)$ in these units. Add $ceil(A/(p-1))$ to each class. The subsequent transformations are monotone.

= Removing terms that cannot contribute

#align(center)[#tab(columns: (auto,auto,auto,auto),align:(left,right,left,right),
  [*Parent $r$*],[*$Y_r$*],[*Parent $r$*],[*$Y_r$*],
  [$r<=5000$],[8,000,000,000],[$14000<r<=20000$],[1,500,000],
  [$5000<r<=8000$],[400,000,000],[$20000<r<=60000$],[60,000],
  [$8000<r<=14000$],[30,000,000],[],[])]
For $x=2r t$ counted above and $x+1<=Y_r$, subtract $floor(S/x)$ if $x+1<=U$ or $x+1$ is composite. Call the resulting scaled value $A_r$. Set $A_r=0$ on $T$. Starting with $2r$, append factors of $t$ in nonincreasing order of their assigned positions. This visits each permitted product once by unique factorization. An odd-only sieve checks compositeness. The terms through $U$ are treated separately on the next page.
#pagebreak()
= A finite tree of binary choices

To divide into cases, take the first 64 odd primes in increasing order from the union of $G$ and the odd primes through 47. At each node the decisions on an initial segment are fixed. An inclusion is impossible if a prime in $T$ divides the proposed prime minus one. In all other cases examine both choices unless the current bound already suffices. A prime outside the list remains optional even if it is small.

For an odd $q<=U$ set $b_q=ceil(S/q)$ unless $q$ was explicitly excluded or some $p in T$ divides $q-1$, in which cases set $b_q=0$. Membership in $P$ implies both $y_q=0$ and $y_(r(q))=1$. Consequently the scaled mass is bounded above by
$ H S rho + sum_(r<=U) (A_r-S rho)y_r + sum_(2<q<=U)b_q (1-y_q)y_(r(q)). $ <binary>
Both sums are over primes. Set $y_r=0$ for $r in T$ and relax all other variables to binary choices, even allowing $y_2=0$ here.

Eliminate primes in decreasing numerical order. If $a_q$ is the current coefficient before price deduction, initially $A_q$, put $c_q=0$ for $q in T$, and $c_q=max(0,a_q-S rho)$ otherwise. The following table gives the largest possible contribution from $q$ in @binary.

#align(center)[#tab(columns:(auto,auto,auto),align:(left,center,center),
  [*Parent value*],[*Maximum*],[*Amount passed to parent*],
  [0],[$c_q$],[0],
  [1],[$max(c_q,b_q)$],[$max(0,b_q-c_q)$])]
Add $c_q$ to the bound and $max(0,b_q-c_q)$ to the parent’s coefficient. At 2 only add $c_2$. Every parent is smaller than its child, so this removes every variable.

#v(4pt)
#theorem[
  *Certificate.* The calculation visits 658 nodes and closes all 294 terminal cases. Its largest scaled upper bound is
  $ 999976552371005 < 10^15. $
  This gives $sigma(P)<=1$ and proves the theorem. #h(1fr) $square$
]

The exact program is #raw("checks/support/high.cpp"). A separate calculation used a different factor enumeration and a precision of $10^16$. It recovered the same terminal cases and the same minimizing prices. Its upper bound was smaller at every leaf.

#pagebreak()
#text(size:22pt, weight:"bold",hyphenate:false)[The first remaining case]
#v(5pt)
#theorem[
  *Theorem.* If a counterexample has exactly 8,146 prime divisors, it has at least *89,001 decimal digits*. Its four largest primes, in descending order, satisfy
  $ q_1>10^4800, quad q_2>10^2200, quad q_3>10^750, quad q_4>10^220. $
]
The proof below combines both congruences in a single approximation. The bounds on this page do not apply to all larger counts. They imply that a counterexample violating any one of them has at least 8,154 factors, by the index congruence and the separate count for $m>=2$.

#block(fill:pale,inset:10pt,width:100%)[
  *Stronger size bounds.* A separate Lean proof gives at least 90,201 digits when $k<8154$. In _Size and prime divisors of an Agoh–Giuga counterexample_, six degree-16 polynomials raise this to 93,001 digits. The upper bound there gives at most 4,000,000 digits when $k=8146$.
]

= Two congruences in one fraction

Use base-ten logarithms throughout this part. For any prime set $A$ write $lambda(A)=op("lcm")_(p in A) (p-1)$. For each of five cutoffs, take the greedy reference $G$ starting at 5. Each new prime is included if no earlier retained prime divides its predecessor. Use
$ g=product G, quad L=lambda(G), quad Delta=g(sigma(G)-1), quad J=g L. $
For each prime $p$ in the reference let $b_p$ be the ratio of the running lcm after inserting $p$ to its previous value. Then $product_(p in G)b_p=L$. Since $g$ is coprime to $L$ and $Delta$ is a unit modulo $g$, take $0<c<J$ with
$ c Delta equiv 1 mod g, quad c g equiv 1 mod L. $

Write $H=P inter G$, $V=product(G without P)$, $T=product(P without G)$, and $B=product_(p in G without P)b_p$. For $p in H$ the weak row gives $T Delta equiv T g/p=V N/p equiv V mod p$. The shifted conditions give $g T equiv V mod lambda(H)$. Hence $T equiv c V$ both modulo $g/V$ and modulo $lambda(H)$. The increment at a retained prime $p$ equals $(p-1)/gcd(p-1,L_"previous")$. Removing earlier primes can only increase it in divisibility order, so $L/B divides lambda(H)$. It follows that
$ V B T equiv c V^2 B mod J. $ <both>
The Euclidean checks on the next page give $abs(t c-j J)>=J/(10^9 t)$ for integers $0<t<J$ and $j$. Applying this to @both with $t=V^2 B$ gives $J<=10^9 V^3 B^2 T$. The latter holds trivially when $t>=J$. As $g T=N V$, this proves
$ N V^4 B^2 >=g^2 L / 10^9. $ <floor>
#pagebreak()
= The four prime thresholds

The two columns on the right are the largest Euclidean quotients. All ten algorithms end with gcd one. They justify $C=10^9$ for both applications of the separation lemma, including when $Delta>0$.
#align(center)[#tab(columns:(auto,auto,auto,auto),align:right,
  [*Cutoff*],[$abs(G)$],[$(g,abs(Delta))$],[$(g L,c)$],
  [315,000],[7,991],[347,327],[162,267],
  [318,000],[8,057],[419,048],[6,139,185],
  [321,000],[8,133],[548,566],[723,077],
  [324,000],[8,199],[330,285],[93,179],
  [327,000],[8,273],[140,306],[204,753])]

Put $n=log N$, $g_0=log g$, $l_0=log L$, $v=log V$, $b=log B$. For the four prime tests, in turn, remove the $r=0,1,2,3$ largest primes from $P$ and call the remaining set $P_r$. By the preceding tests all removed primes exceed $10^8$. Write $U=product(P_r without G)$ and $u=log U$. In each case an upper bound takes the form
$ n<=z g_0+a u+(d-4)v+e. $ <shape>
For $r=0$ use equality. For $r>=1$, both congruences at $q_1$ give $q_1 (q_1-1) divides N/q_1-1$, so $q_1^3<2N$ and $n<1+1.5log(N/q_1)$.

Restore the deleted primes one at a time from smallest to largest, stopping before $q_1$. Initially $Z=V U$. Before restoring $q_i$, the reciprocal deficit of the current set is positive and less than $i/q_i$. As in @diff, that deficit times $Z$ differs from $-Delta/g$ times $Z$ by an integer. Thus the deficit is at least $1/(C Z^2)$. If $Z>=g$ this follows from integrality after multiplying the deficit by $g Z$. It follows that $q_i<i C Z^2$. After restoring each prime replace $Z$ by $Z q_i$.

For $r=2$ use only the 321,000 reference, with $C=10^7$ for $abs(Delta)/g$. Then $log q_2<8+2(v+u)$. For $r=3$ use all five, giving $log q_3<10+2(v+u)$ and $log q_2<30+6(v+u)$. These inequalities give the coefficients on the next page for @shape.
#pagebreak()
= Testing all references on the same primes

For the size test assume $n<=89000$, use $r=0$, and take the first row below. For the remaining rows assume $q_(r+1)<=10^D$ in turn. Use the five references together for the size and fourth-prime tests, and the single 321,000 reference otherwise. In the three single-reference tests replace 9 in the logarithm of @floor by 8, by the third row of the Euclidean table.

#align(center)[#tab(columns:(auto,auto,auto,auto,auto,auto,auto,auto),align:right,
  [*Trial*],[$r$],[$z$],[$a$],[$d$],[$e$],[$x$],[$rho$],
  [Size],[0],[0],[0],[4],[89000],[335873],[300],
  [$D=4800$],[0],[1],[1],[3],[0],[321400],[4801],
  [$D=2200$],[1],[1.5],[1.5],[2.5],[1],[321450],[3301.5],
  [$D=750$],[2],[1.5],[4.5],[5.5],[13],[321650],[3379.5],
  [$D=220$],[3],[1.5],[13.5],[14.5],[61],[321500],[2983.5])]

For each reference define $f(p)=-d log p-2 log b_p$ if $p in G$, and $f(p)=a log p$ otherwise. Write angle brackets for the average over references in use. Combining @floor and @shape gives, with $c_0=9$ or 8 as specified,
$ ⟨ (2-z-d)g_0-l_0-c_0-e ⟩ <= sum_(p in P_r) ⟨ f(p) ⟩ . $
Assign score $rho(x/p-1)+⟨ f(p) ⟩$. At $p>=350000$ the score is nonpositive for the size row. On $350000<=p<=10^D$ in a prime row, the score divided by $a$ is $(D+1)(x/p-1)+log p$, convex in $log p$. Both endpoint values are nonpositive by $log(350000)<6$, $(D+1)(350000-x)>=6 dot 350000$ and $(D+1)x<10^D$.

Let $M$ bound the maximum sum of positive scores on a normal subset of the odd primes below 350,000. Use the exchange search of page 2. Since $sigma(P_r)>1-r/10^8$, the right side of the last display is strictly below
$ M+rho(8146-r-x+x r/10^8). $
The left side exceeds this bound by more than 128, 402, 143, 1063 and 184, respectively. Each trial is impossible. #h(1fr) $square$

The exact checks in #raw("checks/tight/check.py") and #raw("checks/tight/combined.py") enclose each small logarithm using the bit length of $p^1024$ and direct the rounding outward. The four prime thresholds have separate Lean proofs. The 89,001-digit bound at 8,146 factors has an independent integer replay.

#pagebreak()
#text(size:22pt,weight:"bold",hyphenate:false)[The product of any two prime factors]
#v(5pt)
#theorem[
  *Theorem.* Let $3<=p<q$ be odd primes, $B$ a positive integer and $N=B p q$. Suppose
  $ p(p-1) divides B q-1, quad q(q-1) divides B p-1. $ <endpoints>
  Then $(p q)^27<10^13 N^16$. In particular this holds for every pair of distinct prime divisors of a composite solution, regardless of the index or the count.
]

The prime conditions give @endpoints because $N/p-1$ is divisible by $p$ and by $p-1$, which are coprime. The same holds at $q$. The result limits how much of the product two large primes can carry. Even if the other factors are left unrestricted, their product $B$ exceeds $10^(-13/27) N^(11/27)$.

= An additional divisibility

Define positive integers
$ t=(B p-1)/(q(q-1)), quad T=(B q-1)/(p(p-1)), quad D=(B(p+q)-1)/(p q). $
For $D$, reduce the numerator modulo $p$ and $q$ separately. Then
$ D p=B+t(q-1), quad D q=B+T(p-1), quad D p^2=t(q-1)(p+q)+1. $ <Dpair>
Thus $2t<D<B$. Write $h=gcd(p-1,q-1)$, $p=1+h u$, $q=1+h v$. Since $u,v$ are coprime, $(D+t)v=(D+T)u$ gives $f=(D+t)/u in ZZ$. Put
$ F=D u-t v=(B-D)/h, quad E=t v(u+v)-D u^2. $
Expanding the last identity of @Dpair gives $h^2 E=2h F+D-1$. Hence $F,E>0$ and $e=(D-1)/h$ is a positive integer. In this section $n=e f$. Set
$ w=(2t v-2u-e)/h=2 e u-E in ZZ. $
Completion of the square in $E=2e u-w$ gives
$ (h w+(t+2)u+e)^2=t(t+4D)u^2+8t e u-4t w. $ <sqpair>
Reduce modulo $h$, use $D equiv 1 mod h$ and multiply by $f^2$. Since $f u equiv 1+t mod h$, this yields
$ h divides R, quad R=4(t+1)^2+(4-6t)n(t+1)+n^2+4t f^2 w. $ <secondpair>
This step permits $h$ and $f$ to share primes.

#pagebreak()
= Bounding the second quotient

The claim is that
$ D <= 10^4 t^3 e^2 n^2. $ <cost>
Suppose the reverse strict inequality holds. Write $H=sqrt(t D)$, so $H>100t^2 e n$ and $e/u=n/(D+t)<1$. The positivity of $E$ gives $2t v^2>D u^2$, while @Dpair implies $t(q-1)^2<D p^2$. Consequently
$ sqrt(2)H < (2t v)/u < 2 H p/(p-1) <= 3 H, quad
e/f < u/h = (e(D+t))/(f(D-1)) <= (2e)/f . $
The definition of $w$ gives
$ (H e)/(2f)<w<(6H e)/f . $
The lower bound uses $sqrt(2)H-3>H/2$. Thus $4t f^2 w>2t n H>6t n(t+1)$, which makes $R$ strictly positive in this case. The divisibility in @secondpair now implies
$ D/(2e) < h <= R < n^2+16t^2+24t n H. $
Multiplying by $2e$ gives $D<2e n^2+32e t^2+48e t n H$. The three terms on the right are smaller than $D/5000$, $32D/10000$ and $0.48D$, respectively, by the assumed strict inequality and $H^2=t D$. This is impossible and proves @cost.

Since $e<=n$ and $p-1=(D-1)(D+t)/n$, the result is
$ p<(9 D^2)/(4n) <= 45/2 t^(3/4) D^(7/4). $
Now $D<2t q^2/p^2$ by @Dpair. Substitution gives
$ p^18<8 dot 45^4 t^10 q^14 < 6000^2 t^10 q^14. $
Hence $p^9<6000 t^5 q^7$. Finally $N=q+t q^2 (q-1)>4/5 t q^3$ since $q>=5$. It follows that
$ (p q)^27 < 6000^3 (5/4)^16 N^16/t < 10^13 N^16/t. $ <pairfirst>
As $t>=1$, this proves the theorem. #h(1fr) $square$

#v(5pt)
#label[VERIFICATION] \
#raw("lean/Pairs.lean") verifies the theorem from the two divisibilities, and separately from each original congruence. Its bounds are phrased as inequalities between integer powers. The following argument uses a further congruence for a stronger result, proved on paper.

#pagebreak()
= A further congruence for the same pair

#theorem[
  *Refinement.* Under @endpoints, $(p q)^76<10^51 N^45$. The exponent of $N$ in the bound on $p q$ decreases from $16/27$ to $45/76$.
]
Retain the notation from the preceding pages. Define
$ A=n^2+(4-6t)(t+1)n+4(t+1)^2, quad P=n+(t+2)(t+1), $
$ C=n^2-(10t^2+10t-4)n+4(t+1)^2, $
$ lambda_0=R/h, quad r=f lambda_0, quad z=h/f=(D-1)/n. $
Here $r$ is an integer by @secondpair. The quantity $z$ is positive and may be nonintegral. Multiply @sqpair by $f^2$ and substitute $D=1+e h$. The result is
$ 0 &=h^2 f^2 w^2+2h f w[(t+2)(e h+t+1)+n] \
    &quad+4(1-t e h)(e h+t+1)^2+(4-6t)n(e h+t+1)+n^2+4t f^2 w. $ <lifted>
The terms constant in $h$ sum to $R=h lambda_0$. Divide by $h$ and reduce modulo $h$ to obtain
$ 0 equiv lambda_0+2 f w P+e [8(t+1)-4t(t+1)^2+(4-6t)n] mod h. $
Multiply by $2t f$ and use $4t f^2 w equiv -A mod h$. Thus $h divides J$, where
$ J &= P A -2t n[8(t+1)-4t(t+1)^2+(4-6t)n]-2t r \
    &= n^3+a n^2+b n+c-2t r, $
$ a=7t^2-7t+6, quad b=2t^4-4t^3-18t^2+12, quad c=4(t+1)^3(t+2). $
In particular $M=J/z=f(J/h)$ is integral.

In @lifted substitute $h=f z$, $e=n/f$ and $4t f^2 w=z r-A$. Multiplying by $16t^2/z$ gives
$ 0=r^2 z^3-(64t^3 n^3+2r C)z^2+(C^2-48t^3 (3t+4)n^2+8t r P)z-8t J. $
Put $H_1=C^2-48t^3 (3t+4)n^2+8t r P-8t M$. Division by $z^2$ gives
$ 0=(r^2-64t^3 M)z+64t^3 (J-n^3)-2r C+H_1/z. $ <smallinteger>

#pagebreak()
= Two integer errors smaller than one

Suppose $D>10^12 t^(13/3)n^(10/3)$. By @cost, $D<=10^4 t^3 n^4$, hence $n>10^12 t^2$ and $z>5 dot 10^11 t^(13/3)n^(7/3)$. The preceding bounds on $w$ still apply, since $e/u<1$ and $sqrt(t D)>6t+10$. Thus
$ 0<R<26t n sqrt(t D), quad 0<r<52t^(3/2)n^2/sqrt(D)<10^(-4)n^(1/3). $
From $3t^2<=a<=7t^2$, $abs(b)<=36t^4$, $c<=96t^4$, $abs(C-n^2)<=36t^2 n$ and $P<=2n$ it follows that
$ 2t^2 n^2<J-n^3<8t^2 n^2, quad 0.9n^2<C<1.1n^2, $
$ 0<M<2n^2, quad 0<H_1<2n^4. $
For $M$ use $J<2n^3$ and $z>n$. For $H_1$ a lower bound is $0.81n^4-336t^4 n^2-16t n^2$ and an upper bound is $1.21n^4+16t r n$.

Equation @smallinteger now yields
$ abs(r^2-64t^3 M)<=(512t^5+3r)n^2/z+2n^4/z^2<1. $
Indeed $t^5 n^2/z<(t^2/n)^(1/3)/(5 dot 10^11)$ and $r<n^(1/3)$. Therefore $r^2=64t^3 M$. Now $2r C=64t^3 (J-n^3)+H_1/z>128t^5 n^2$, giving $r>50t^5$ and $n>10^15 t^15$. Comparing terms of order $n^2$ in the same identity gives
$ abs(64t^3 a-2r)<=(64t^3 (36t^4 n+96t^4+2t r)+72r t^2 n)/n^2+2n^2/z<1, $
since $r<n^(1/3)$, $n>10^15 t^15$ and $z>5 dot 10^11 n^(7/3)$. Hence $r=32t^3 a$. Substituting,
$ (64t^3 (J-n^3)-2r C)/(64t^3)=[b+a(10t^2+10t-4)]n+c-2t r-4a(t+1)^2>0. $
The coefficient is at least $8t^4$, and the remaining terms sum to at least $-560t^6$. This contradicts @smallinteger since $H_1>0$.

Thus $D^3<=10^36 t^13 n^10$. As $p<9D^2/(4n)$ and $D<2t(q/p)^2$, $p^44<(9/4)^10 10^36 2^17 t^30 q^34$, so $p^22<10^23 t^15 q^17$. Using $t q^3<5N/4$ gives $(p q)^22<10^25 N^13 t^2$. Multiplying by the square of the first bound in @pairfirst yields the claim. #h(1fr) $square$
