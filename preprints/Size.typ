#set document(title: "Size and prime divisors of an Agoh–Giuga counterexample", date: none)
#let ink = rgb("#142c37")
#let teal = rgb("#30465c")
#let pale = rgb("#f3f5f7")
#let label(body) = text(font: "Helvetica Neue", weight: "bold", size: 9pt, tracking: .6pt, fill: teal, body)
#set page(paper: "us-letter", margin: (x: 0.98in, top: 0.93in, bottom: 0.93in),
  header: [#label[NUMBER THEORY] #h(1fr) #label[AGOH–GIUGA #h(4pt) / #h(4pt) SIZE BOUNDS]],
  footer: [#line(length: 100%,stroke: (paint: teal, thickness: 0.5pt))
    #text(size: 8pt, fill: ink)[Generated primarily by Claude and ChatGPT #h(1fr) 28 Dec 2026 #h(1fr) Computational report #h(1fr) #context counter(page).display("1 / 1",both: true)]])
#set text(font: "Libertinus Serif", size: 11pt, fill: ink, lang: "en")
#set math.equation(numbering: "(1)")
#set par(justify: true, leading: .61em)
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
#eyebrow[COMPUTATIONAL REPORT  /  28 DECEMBER 2026]
#text(size:24pt,weight:"bold",tracking:-.4pt,hyphenate:false)[Size and prime divisors of an \ Agoh–Giuga counterexample]
#v(8pt)
#theorem[
  *Main result.* Every composite solution $N$ of either congruence would satisfy
  $ N>2 dot 10^67550, quad omega(N)>=8146, quad omega(lambda(N))>=375. $
  Its largest prime factor would exceed 1,020,000, and its second largest would exceed 500,000.
]
Here $omega$ counts distinct prime divisors and $lambda$ is the Carmichael function. The finite checks require additional witnesses outside this release. *The conjecture remains open.*

#sub[How many digits could it have?]
Let $k=omega(N)$ and let $d$ be the number of decimal digits of $N$. The upper bound depends on the actual number of prime factors.
#align(center)[#gridtab(columns:(auto,auto,auto),align:(left,right,right),
 [*Factor count*],[*Minimum digits*],[*Maximum digits*],
 [$k=8146$],[93,001],[4,000,000],
 [$k=8154$],[67,551],[1,024,000,000],
 [General $k$],[67,551],[$4,000,000 dot 2^(k-8146)$])]
No count below 8,146 or between 8,146 and 8,154 can occur. Even an explicit interval of this size leaves too many possibilities for an exhaustive search.

#sub[What the calculations certify]
The unrestricted height proof uses twelve polynomial tables and 19 small-prime cases. Every table is checked on integer data. One computation uses congruences in two homogeneous coordinates. A second expands the resulting polynomials and checks the coefficients on the required progressions. The latter also gives the factor 2 in the main result.

The companion note, _Prime factor bounds for the Agoh–Giuga conjecture_, proves the 8,146 and 375 bounds, the four large primes at the first count, and a bound for the product of two arbitrary factors. Separate Lean certificates cover the count, all four special prime thresholds, a restricted height of 90,201 digits and the first pair bound.
#pagebreak()
#chapter[The exact arithmetic condition]
For an integer $N>=2$, the prime tests of Giuga and Agoh are respectively
$ sum_(a=1)^(N-1) a^(N-1) equiv -1 mod N, quad N B_(N-1) equiv -1 mod N. $
In the second formula, $N B_(N-1)+1$ must be $N c/d$ for an integer $c$ and positive $d$ coprime to $N$. The question is whether any composite integer passes either test.

#sub[The same prime factors must pass two conditions]
Suppose a composite $N$ passes the first test. For a prime $p divides N$, append the zero term at $N$ and split the sum modulo $p$ into $N/p$ complete blocks. The nonzero residues form a cyclic group, so a block contributes $-1$ when $p-1 divides N-1$, and zero otherwise. This forces
$ p divides N/p-1, quad p-1 divides N-1. $ <rows>
The first condition gives squarefreeness. An even composite would then have an odd prime factor, contradicting the second condition. Conversely, @rows for every prime divisor suffices by the same calculation and the Chinese remainder theorem.

The Bernoulli version has the same composite solutions. For odd $N$, the von Staudt–Clausen theorem writes $B_(N-1)$ as an integer minus the sum of $1/p$ over primes with $p-1 divides N-1$. After multiplying by $N$, reduction at each $p divides N$ leaves exactly the condition above. For even composite $N$, the Bernoulli number is zero. The Bernoulli argument in the accompanying Lean sources gives the formal equivalence used by the Lean proofs.

#sub[The reciprocal sum is fixed to within one unit]
Write $P$ for the set of actual prime divisors. It is *normal*, meaning no member divides another minus one. Indeed such a divisor would divide both $N$ and $N-1$. For every $p in P$, the cofactor sum $sum_(q in P) N/q$ is one modulo $p$. Thus
$ N=product_(p in P)p, quad sigma(P):=sum_(p in P)1/p=m+1/N, quad m in ZZ_(>=1). $ <identity>
Positivity follows since the cofactor sum exceeds one. The two quantities $N$ and $P$ must be related by the displayed product throughout.

#note[*Count information used below.* The companion proof gives $k equiv m+1 mod 8$ and $k>=329135$ when $m>=2$. Thus $k<8154$ implies $m=1$ and $k=8146$.]
#pagebreak()
#chapter[How a polynomial bounds the product]
Write $z=log_2 N$. Each prime $p in P$ gives the congruence $N equiv p mod p^2$ and, for every prime power $m divides p-1$, also $N equiv 1 mod m$. The tables use these values. Each row records a modulus $m>1$, a residue $r$, and an integer multiplicity $1<=k<=d$ for table degree $d$. The moduli in one table are pairwise coprime. A row is active when its assigned prime $p$ belongs to the specified portion of $P$. Write $D(P)$ for the product of all active $m^k$.

#sub[Local divisibility]
Take independent integral linear forms $U(x)=a x+b$, $V(x)=c x+h$ and an integral homogeneous polynomial
$ F(U,V)=sum_(i=0)^d f_i U^i V^(d-i), quad f(x)=F(x,1). $
Write $f^([j])(w)$ for the coefficient of $y^j$ in $f(w+y)$. The test
$ m^(e-j) divides f^([j])(w) quad (0<=j<e) $ <local>
ensures $m^e divides F(U,V)$ if $U equiv w V mod m$. Expand in powers of $U-w V$ to see this. The test does not require division by $V$ at the unknown integer.

#sub[Two uses of the same test]
Choose a threshold $1<=t<=d$.
- When $k<t$, check $V(r)$ invertible modulo $m$ and take $w=U(r)/V(r) mod m$. Test @local with $e=k$. Each active row contributes $m^k$.
- When $k>=t$, check $U(r) equiv V(r) equiv 0 mod m$. An active row contributes $m^d$. For $k<d$, also verify $U(x) equiv w V(x) mod m$ as an identity of coefficients and test @local with $e=d-k$. This supplies $m^(d-k)$ at *every* integer, whether the row is active or absent.

Put $Z=product_(k>=t)m^(d-k)$ over the second group. An active exponent of $d$ pays for both $d-k$ and $k$. Thus
$ Z D(P) divides F(U(N),V(N)). $ <divisor>
In degree one use two independent linear forms directly. Both vanish modulo every active modulus, and they cannot vanish simultaneously over the integers. In this case $Z=1$.
#pagebreak()
#chapter[From divisibility to an inequality]
#sub[Checking nonvanishing]
Higher degrees require $F(U(N),V(N))!=0$. Each table includes a small prime $s$ with $s divides.not (a h-b c) f_d$ and with no root of $f$ in $FF_s$. The determinant rules out a zero pair. The leading coefficient rules out the point at infinity. Checking all $s$ possible field elements therefore suffices.

Fix an integer reference height $B>0$. Write $U_* = 2^B abs(a)+abs(b)$ and $V_* = 2^B abs(c)+abs(h)$. The absolute value at $N<=2^B$ is at most
$ R=sum_(i=0)^d abs(f_i) U_*^i V_*^(d-i). $
Use the larger linear bound for degree one. Let $H$ be an integer with $R<=Z dot 2^H$. For larger $N$ both linear bounds scale by at most $N/2^B$. Hence @divisor yields
$ log_2 D(P) <= H+d max(0,z-B). $ <height>
It is sufficient to take $H=1+op("bits")(R)-op("bits")(Z)$, where $op("bits")$ is the binary length of a positive integer.

#sub[How the forms are found]
The required residues for large multiplicities are combined using the Chinese remainder theorem. A reduced basis of linear forms vanishing at that combined residue supplies $U$ and $V$. The complementary exponent $d-k$ in @local leaves fewer conditions in the resulting polynomial. In particular all $k=d$ conditions have already been imposed.

A single substitution combines the remaining residues $w$. At order $j$, the Taylor coefficient is a multiple of $product m^max(0,e-j)$. This describes a triangular lattice. A search for a short vector supplies the polynomial. Its success is certified by the integer tests above, independently of the reduction algorithm. Some of the largest calculations were performed in successive batches of moduli and then checked against all the original congruences.

#note[*Source of the method.* The starting point is the local polynomial divisibility and graph argument of #link("https://arxiv.org/abs/2612.08266v1")[Grau and Sánchez Galán]. The tables here were computed separately. The same test works on a primitive pair of integers, a fact used on pages 13–15.]
#pagebreak()
#chapter[The unrestricted size test]
Let $S=2^32$ and take integer lower estimates $L(p)$ with
$ L(p)<=S log_2 p<=L(p)+2. $
Normalize $p$ to $v in [1,2)$ and record the exponent. For each of 32 steps square $v$, divide by two if necessary, and round down to a multiple of $2^(-63)$. Double the recorded integer and add the bit for division by two. Rounding reduces a logarithm by at most $2^(-62)$ per step. The accumulated loss after doubling is less than one, and the final unused fraction is less than one.

#sub[The nineteen initial cases]
For $X$ equal to 900,000 or 550,000 take $A=X L(X)$ and weights $max(0,ceil(A/p)-L(p))$ below $X$. Larger primes satisfy $A/p<=S log_2 p$. By @identity, $S z>A-sum w_p$, summing over selected primes. To bound this sum, fix the compulsory small primes, remove the forbidden primes, and isolate the compulsory ones. Take the first unused prime $p$ and group it with every unused larger prime $q$ having $p divides q-1$. Each group contributes at most the larger of its center weight and the total weight of its leaves.

Of the 15 normal initial sets through 13, all 14 other than $5,7,13$ give $z>446676$ at $X=900000$. In that remaining case, at $X=550000$, the first missing member of $17,19,23,37,59$ gives respectively $z>421515$, $440110$, $247899$, $245717$ or $232661$. It remains to consider solutions containing all eight compulsory primes.

#sub[Charging the polynomial divisors]
Set $B=224231$, $J=420670000$, $R_0=119955$ and $A=20439619 J L(10)$. Eligible primes are 5, 7, 13 and all other odd primes compatible with the eight fixed primes and the exclusions of 3 and 11. Put $E_p=2L(p)+sum L(m)$ over the listed prime powers $m divides p-1$. Each multiplicity $k_(i p)$ applies to $p^2$ and all those powers. A zero multiplicity omits every row for that prime. With table coefficients $c_i$ take
$ w_p=max(0,ceil(A/p)-J L(p)-R_0 E_p sum_i c_i k_(i p)). $
For $p>=4800000$, $A/p<=J S log_2 p$. Let $W$ bound the total weight on a normal set. The strict mass inequality and @height imply
$ A<W+J S z+R_0 S sum_i c_i (H_i+d_i max(0,z-B)). $ <master>
#pagebreak()
#chapter[The twelve integer certificates]
The main list has 155,418 eligible odd primes below 4,800,000. The star calculation on page 5 can split a leaf between multiple centers that it conflicts with, provided its portions sum to its original weight. The calculation moves portions of the weight of 167 from 83 to 17 other centers $r$ with $167 divides r-1$, obtaining
$ W=117199638276216046091343517. $

#align(center)[#gridtab(columns:(auto,auto,auto,auto,auto),align:(center,right,right,right,right),
 [*Degree*],[*$c_i$*],[*Congruences*],[*$H_i$*],[*Expanded height*],
 [20],[1,000],[63,175],[4,668,565],[4,668,561],
 [19],[617],[59,831],[4,433,486],[4,433,484],
 [18],[340],[60,048],[4,218,059],[4,218,058],
 [16],[157],[62,023],[3,771,160],[3,771,159],
 [14],[81],[57,080],[3,315,883],[3,315,881],
 [12],[33],[53,420],[2,870,958],[2,870,957],
 [8],[15],[42,191],[1,942,881],[1,942,878],
 [6],[7],[31,792],[1,470,948],[1,470,946],
 [4],[4],[29,276],[1,030,641],[1,030,640],
 [1],[2],[10,944],[269,471],[269,471],
 [1],[1],[15,526],[350,083],[350,083],
 [1],[1],[7,533],[224,232],[224,232])]

The expanded heights follow by substituting the two linear forms, dividing the polynomial coefficients by $Z$ exactly, and bounding the ordinary coefficient sum with each term scaled by $2^(B j)$ in degree $j$. They also satisfy @height. Two independent programs checked them.

With these heights, $sum c_i H_i=9838235862$ and $sum c_i d_i=42067$. The margin at $z=B$ in @master and the maximum cost per additional bit are
$ G &= A-W-J S B-R_0 S sum c_i H_i=3904009661262797818323, \
 C &= S(J+42067R_0)=23479800163792322560. $
Since $4G-665C=1971536129296770892>0$, $z>224397+1/4$. Every earlier case already exceeds this threshold. Comparing fourth powers proves
$ N>2^(224397+1/4)>2 dot 10^67550. $ <main-size>

#pagebreak()
#chapter[A prime divisor above 1,020,000]
Suppose all prime divisors are at most $Y=1020000$. Of the fifteen normal sets of primes through 13, set aside $5,7,13$. Split the choice $5,7$ according to the presence of 23. In the resulting fifteen cases the star calculation on page 5, using weights $ceil(S/p)$ through $Y$, gives at most $4263690896<S$. This contradicts @identity.

The remaining case includes $5,7,13$. Here and on pages 8 and 12, eligibility excludes only 3, 11 and primes that equal one modulo 5, 7 or 13. There are 45,814 eligible primes through $Y$. Use five new polynomials of degree ten, with $B=224231$. The inequality on page 6 gives $z>B$, so @height becomes
$ log_2 D_i (P)-d_i z<=H_i-d_i B. $ <normalized>
The right side is independent of the size of the unknown integer.

#align(center)[#gridtab(columns:(auto,auto,auto,auto,auto,auto),align:(left,right,right,right,right,right),
 [*Coefficient*],[16],[8],[4],[2],[1],
 [*Height*],[3,313,148],[3,315,818],[3,308,171],[3,317,538],[3,307,724])]
Here $J=sum c_i d_i=310$, $A=860000 J L(10)$ and $s=J S/2048$. Use the assigned $E_p$ from the new tables, defined as on page 5. Let
$ w_p=ceil(max(0,ceil(A/p)+J(L(p)+2)-E_p sum_i c_i k_(i p))/s). $
The term with a plus sign pays for $J z$ using $z=sum_(p in P) log_2 p$. By @normalized and @identity,
$ A<s sum_(p in P) w_p + S sum_i c_i (H_i-d_i B). $ <capineq>

#sub[Checking the conflict edges]
For each incompatible pair $p<q$ with $p divides q-1$, an edge can carry a nonnegative integer $f_(p q)$. The sum incident to each vertex is at most $2w_p$. Every edge has at least one missing endpoint. Hence
$ 2sum_(p in P) w_p<=2sum_p w_p-sum_(p<q) f_(p q)=:W. $ <match>
The 25,797 supplied allocations give $W=11261158538$. Subtraction in twice @capineq gives
$ 2A-s W-2S sum_i c_i (H_i-d_i B)=1205134665440128>0. $
This is impossible. The result follows for every composite solution by @main-size. #h(1fr) $square$
#pagebreak()
#chapter[Two primes above 500,000]
Here the largest prime is unrestricted. Suppose that at most one prime divisor exceeds $Y=500000$. Write $P_0$ for the rest and $x=sum_(p in P_0) log_2 p$. From @identity,
$ sigma(P_0)>1-1/Y, quad z<=3x/2+1/2. $ <oneexcept>
If there is an exception $q$, write $N=q A$. The two conditions at $q$ give $q(q-1) divides A-1$, so $q^2<2A$, proving the second bound. Without an exception $x=z$.

The same fifteen initial cases as on page 7 have weight at most 4,195,616,210. Even adding $ceil(S/Y)$ gives less than $S$. The remaining case has 23,788 eligible primes. Use two families of five cubics at $B=240000$, with coefficients $16,8,4,2,1$ in that order. Now $J=sum c_i d_i=93$.

#align(center)[#gridtab(columns:(auto,auto,auto,auto,auto,auto),align:(left,right,right,right,right,right),
 [*Range*],[*$H_0$*],[*$H_1$*],[*$H_2$*],[*$H_3$*],[*$H_4$*],
 [$z<=B$],[808,295],[821,246],[818,912],[821,253],[818,948],
 [$z>B$],[970,561],[932,523],[936,701],[918,297],[920,155])]
Below the reference take $alpha=0$, $K_i=H_i$, $M=2200000$. Above it take $alpha=3/2$, $K_i=H_i-3B$, $M=733000$. By @height and @oneexcept, the two cases satisfy
$ sum_i c_i log_2 D_i (P_0)-alpha J x<=sum_i c_i K_i+J/2 1_(z>B). $
For each range define $E_p$ using that family’s own assigned powers. Use $A=M J L(10)$, $s=J S/1024$ and the weights
$ w_p=ceil(max(0,ceil(A/p)+alpha J(L(p)+2)-E_p sum_i c_i k_(i p))/s). $
After applying @match, a necessary condition is
$ 2(A-ceil(A/Y))<s W+2S sum_i c_i K_i+J S 1_(z>B). $

#align(center)[#gridtab(columns:(auto,auto,auto,auto),align:(left,right,right,right),
 [*Range*],[*Edges*],[*$W$*],[*Left minus right*],
 [$z<=B$],[11,737],[14,405,730,782],[2,223,531,757,715,518],
 [$z>B$],[12,877],[4,824,206,632],[1,815,284,683,929,098])]
Both differences are positive. This proof uses no separate height theorem and allows every prime count. #h(1fr) $square$
#pagebreak()
#chapter[The third through tenth largest primes]
#align(center)[#gridtab(columns:(auto,auto,auto,auto),align:(right,right,right,left),
  [*Rank $r+1$*],[*Strict cutoff $Y$*],[*Reference size*],[*Cases for $h$*],
  [3],[366,000],[9,114],[0–1, 2],
  [4],[335,500],[8,456],[0–2, 3],
  [5],[324,800],[8,222],[0–3, 4],
  [6],[322,200],[8,158],[0–4, 5],
  [7],[321,300],[8,142],[0–5, 6],
  [8],[321,050],[8,134],[0–5, 6, 7],
  [9],[321,000],[8,133],[0–5, 6, 7, 8],
  [10],[321,000],[8,133],[0–5, 6, 7, 8, 9])]
In every row the indicated prime must strictly exceed $Y$. Suppose instead that at most $r$ primes exceed $Y$. Write $A=P ∩ [1,Y]$ and let $h$ count the primes above $T=10^8$. In the indicated interval $j<=h<=i$, allowing $j=i$, the result is
$ sigma(A)>1-j/T-(r-j)/Y . $ <rankmass>
Every compatible set through 13 other than $5,7,13$ has weight at most 4,194,948,953 with $ceil(S/p)$ through 366,000. Adding $ceil(9S/321000)$ still contradicts @rankmass.

#sub[Lower bound by simultaneous congruences]
Use decimal logarithms for this comparison. Scan primes from 5 through $Y$ to form a greedy normal set $G$. Write $g=product G$, $L=op("lcm")_(p in G) (p-1)$ and let $b_p$ be each running lcm increment. Put $nu=floor(sigma(G))+1$, $D=g(nu-sigma(G))$ with $0<D<g$ and choose $c$ satisfying
$ c D equiv -1 mod g, quad c g equiv 1 mod L, quad 0<c<g L. $
Let $V=product(G ∖ A)$, $U=product(P ∖ G)$, $B=product_(p in G ∖ A)b_p$. Then $N V=g U$. Each common member $p$ gives $U D equiv -V mod p$ by @rows. The retained shifts have lcm divisible by $L/B$. Thus $U equiv c V$ both modulo $g/V$ and modulo $L/B$, giving $V B U equiv c V^2 B mod (g L)$.

For all seven references, the Euclidean quotient bounds give $abs(t c-a g L)>=g L/(10^9 t)$ for integers $0<t<g L$ and $a$, and likewise for $(g,D)$. Apply this at $t=V^2 B$, using the trivial bound when $t>=g L$, to get $g L<=10^9 V^3 B^2 U$.
#pagebreak()
#chapter[Putting the two estimates together]
Write $ell_p=log_(10)p$, $n=log_(10) N$, and $H(C)=sum_(p in C)ell_p$. Multiplying the bound on page 9 by $g$ gives
$ sum_(p in G) (2 dot 1_(p in A)-1)(2ell_p+log_(10)b_p)<=n+9. $ <heightleft>
Remove up to $i$ of the largest exceptions, removing all if fewer are present. The remaining exceptions have product $R<=T^(r-i)$. Put $W=H(A △ G)$. When restoring the deleted primes $q_a$, ranked from largest downward, the deficit $m-sigma(C)$ of the current set $C$ just before restoring $q_a$ is positive and below $a/q_a$ by @identity. Multiplying that deficit by
$ Z=10^W R product_(b>a) q_b $
over the already restored primes clears its difference from $D/g$. The separation bound for $(g,D)$ gives deficit at least $1/(10^9 Z^2)$ for $Z<g$. For $Z>=g$, integrality after multiplication by $g Z$ gives the same result. Thus
$ log_(10) q_a<=10+2(W+log_(10) R+sum_(b>a) log_(10) q_b). $
Use this recurrence down through the second prime and use $q_1^3<2N$ for the largest. With $x=3^i$ and $J=(x-3)/2$, the resulting geometric sum gives
$ n<=3/2 H(A)+1+J(W+5)+4x(r-i). $ <heightright>
This also holds when there is no exceptional prime. Combining @heightleft and @heightright gives
$ 0 &<= (x+1) log_(10)g+2log_(10)L+5(x+1)+8x(r-i) \
 &quad+ sum_(p in A)[x ell_p-2 dot 1_(p in G) ((x+1)ell_p+2log_(10)b_p)]. $ <necessary>
Here the last term involving $b_p$ is used only for $p in G$.

For each of the 22 cases, multiply @necessary by $S log_2 10$, use a positive price on @rankmass and round the coefficients upward as on page 5. The edge bound @match contradicts the result each time. The smallest positive integer margin is 13,686,501,227,618. The finite comparisons use outward rounding. The independent replay checks every one of the 174,497 edge allocations. No lower bound on any other rank was assumed.
#pagebreak()
#chapter[A count for every cutoff through 321,000]
Let $X=321000$, $N_P (y)=abs({p in P : p>y})$ and let $g(y)$ count the greedy reference primes through $y$. For a real cutoff $0<=y<=X$, take $j$ to be the first row whose endpoint is at least $y$.

#align(center)[#gridtab(columns:(auto,auto,auto),align:(center,right,right),
 [*$j$*],[*Endpoint*],[*Lower bound on $N_P (y)+g(y)$*],
 [1],[49,638],[8,146],
 [2],[99,276],[8,145],
 [3],[198,552],[8,144],
 [4],[274,236],[8,143],
 [5],[321,000],[8,142])]
Set $S=10^15$ on this page. For odd primes $p<=X$, define
$ b_p=ceil(X S/p)-S, quad w_p=10j b_p+113 S dot 1_(p<=y). $
The sum of $b_p$ on the 8,133-element reference is $B=312865295150946759572$. The star calculation gives $sum_(p in P,p<=X)w_p<=10j B+113 S g(y)$.

To verify this for every $y$, partition by the exact prime set through 13. For the one choice $5,7,13$, branch on the first missing member of the greedy list through 257, or on no omission. This gives 34 branches. Each crossing of a prime changes at most one group in its branch. With center weight $C$ and leaf total $L$ before any change, passing the center replaces $max(C,L)$ by $max(C+113S,L)$. After crossing $i$ leaves the maximum is $max(C+113S,L+113i S)$. The verifier updates these quantities and the reference total in increasing order of primes. Between consecutive primes they are constant.

As $X/p-1<=0$ beyond $X$, @identity implies
$ N_P (y)+g(y)>(10j(X S-B)+(113-10j)k S)/(113S). $
Inserting $k>=8146$ and rounding gives the table. For instance,

#align(center)[#gridtab(columns:(auto,auto,auto,auto),align:(left,right,right,right),
 [*Cutoff*],[100,000],[200,000],[300,000],
 [*Greedy count*],[2,908],[5,352],[7,670],
 [*Prime factors above cutoff*],[≥5,236],[≥2,791],[≥472])]
#pagebreak()
#chapter[When the prime count is 8,146]
#theorem[
  *Restricted height.* If $k<8154$, then $N>2^308940>10^93000$. The largest four prime factors are excluded only from the finite weight sum. The congruences continue to apply to the whole number $N$.
]

The count consequences on page 2 give $k=8146$. The fourth-prime theorem in the companion note gives four primes above $10^220$. Removing the largest four leaves 8,142 primes $A$ with $sigma(A)>1-4 dot 10^(-220)$. Every initial choice through 13 except $5,7,13$ is excluded by the mass weights $ceil(321000 S/p)-S$ through 321,000. Here $S=2^32$ again.

#sub[Six degree-sixteen tables]
Suppose $z<=308940$. The following are the coefficients and height bounds for six tables at this binary height. Only the members of $A$ activate rows.
#align(center)[#gridtab(columns:(auto,auto,auto,auto),align:(left,right,right,right),
 [*$c_i$*],[32],[16],[8],
 [*$H_i$*],[4,954,937],[4,954,382],[4,954,187],
 [*$c_i$*],[4],[2],[1],
 [*$H_i$*],[4,955,018],[4,954,887],[4,954,220])]

Take $J=1008$, $s=10000$, $V=57638090 J s L(10)$ and $R=1669972 J L(10)$. On the eligible primes through 345,144 use
$ w_p=max(0,ceil(V/p)-R-2s E_p sum_i c_i k_(i p)). $
Beyond the cutoff $V/p<=R$. By @height and $4V<10^220$,
$ V-1-8142 R<sum_(p in A)w_p+2s S sum_i c_i H_i. $
Splitting on the first missing greedy member through 107 gives an upper bound of 8,066,977,938,050,568,923,457,753 on the weight sum. Substituting gives a left side larger by 6,810,501,194,004,017,062, a contradiction.

#note[*More restrictions at this count.* A separate joint test on consecutive reciprocal deficits forces 1,356 named primes carrying mass above 0.94785. Their two types of congruence determine a residue class modulo an integer of 13,118 digits. At least 3,101 distinct primes divide $lambda(N)$. This supplementary restriction requires separate computational witnesses.]

#pagebreak()
#chapter[An upper bound for each factor count]
#theorem[
  *Theorem.* For every possible $k=omega(N)$,
  $ N<10^(4000000 dot 2^(k-8146)). $
  In particular $k=8146$ permits at most four million decimal digits. The exponent doubles for each additional prime.
]

Write $p_1<dots.c<p_k$ for the prime divisors of $N$. Put $A_i=product_(j<=i)p_j$, $H_i=log_2 A_i$, $delta_i=m-sum_(j<=i)1/p_j$. Take $A_0=1$. For $i<k$, @identity gives $delta_i>0$ and $A_i delta_i$ is integral. The last two primes will be handled as a pair. Write $u=k-2>=8144$.

#sub[Passing a block of primes]
For each $i<u$ there is some $1<=d<=k-i$ with $p_(i+d)<d(d+1)/delta_i$. Otherwise the remaining reciprocal sum is at most $delta_i sum_(d>=1)1/(d(d+1))=delta_i$, whereas it equals $delta_i+1/N$. Set $j=min(d,u-i)$, so $j<=d<=j+2$. For any $b$ with $delta_i>=2^(-b)$,
$ H_(i+j)-H_i<j b + j log_2 ((j+2)(j+3))<= j b +7(2^j-1). $ <block>
Use $j+3<=2^(j+1)$ and $2j(j+1)<=7(2^j-1)$ by induction. Taking $b=H_i$ and iterating at the end of each block gives
$ H_u+7<=2^(u-i)(H_i+7). $ <double>

#sub[Where to start]
Let $s$ count prime divisors through $Y=10^10$. The claim is
$ H_u<5400000 dot 2^(u-8144). $ <target-upper>
For $s>=8140$, take $i=min(s,u)$ in @double. Since $H_i<=34i$ and $(34i+7)2^(-i)$ decreases, the coefficient of $2^(u-8144)$ is at most $16(34 dot 8140+7)<5400000$.

Two estimates on the first $s$ primes will be used for the remaining cases. First, $delta_s>(8134.7-s)/321000$. Second, when $s<=8139$ and $delta_s<3 dot 10^(-9)$, $H_s<136000$. Both estimates are checked on page 15.
#pagebreak()
#chapter[Bounding the positive deficit]
For $s<=8134$ put $v=8135-s$. Then $delta_s>v/500000$. Apply the block argument at $s$ and set $i=min(s+d,u)$. The prime $p_(s+d)>Y$ implies $d(d+1)>20000v$. Hence $d>v+20$, since $(v+20)(v+21)/v<20000$ for $1<=v<=8135$. In particular $i>=8141$. When $8135<=s<=8139$ and $delta_s>=3 dot 10^(-9)$, it follows that $d(d+1)>30$, again giving $i>=8141$.

In both cases $p_i<10^9 (i+2)(i+3)$. Write $i=8141+a$. Then $H_i<i(56+2a)$ since $i+3<2^(13+a)$. Applying @double proves @target-upper because $(i(56+2a)+7)2^(-a)$ decreases and $8(8141 dot 56+7)<5400000$.

#sub[The five remaining cases]
Now $8135<=s<=8139$, $delta_s<3 dot 10^(-9)$ and $H_s<136000$. Bound growth above $A_s$ by numbers $z_t$ starting with $z_0=0$. Use the indicated number $a_s$ of initial steps with the stronger estimate on the next page.
$ b_t=cases(1650+2720(s-8135)+2z_t & t<a_s, 136000+z_t & t>=a_s), quad z_(t+1)=z_t+b_t+7. $ <iteration>

#align(center)[#gridtab(columns:(auto,auto,auto,auto),align:(right,right,right,right),
  [*$s$*],[*$a_s$*],[*First test*],[*$136000+z_(8144-s)+7$*],
  [8,135],[5],[1,650],[5,384,064],
  [8,136],[4],[4,370],[4,977,392],
  [8,137],[2],[7,090],[5,260,640],
  [8,138],[1],[9,810],[4,666,368],
  [8,139],[0],[—],[4,352,224])]
For $0<=t<u-s$ the required property is
$ H_(s+t)-H_s<=z_t quad ==> quad delta_(s+t)>=2^(-b_t). $ <deficit>
It follows from the denominator for $t>=a_s$. In @iteration the increments $b_t+7$ at least double, including at the transition by direct substitution. Therefore $(2^j-1)(b_t+7)<=z_(t+j)-z_t$. Using @block at successive block endpoints gives $H_u<=136000+z_(u-s)$. The last column proves @target-upper at $u=8144$, and doubles at each later step. No estimate is needed at a skipped point.
#pagebreak()
#chapter[Forty-eight polynomial checks]
Fix $i=s+t$ and write $a=A_i$, $b=a delta_i=m a-sum_(p divides a)a/p$ with the sum over primes. Then $gcd(a,b)=1$, since $b equiv -a/p mod p$ at each $p divides a$. Moreover $-a equiv p b mod p^2$. A failure of @deficit gives $0<b<=a/2^(b_t)$.

Use the primitive pair $(-a,b)$ in the test of pages 3–4 with only the moduli $p^2$ and residues $p$. The affine forms become homogeneous linear forms in this pair. All congruences used for @divisor hold by homogeneity. The no-root test still applies since the pair is primitive. The linear bounds at $2^(b_t)$ scale by at most $a/2^(b_t)$. With $C$ the first $s$ primes and four degree-eight forms for each of the twelve steps, this gives
$ 2sum_(p in C) k_(j p) log_2 p <= K_(j t) + 8(H_s+z_t-b_t), $
where $K_(j t)$ is the checked height. All four tables use only prime factors in $C$ to activate rows.

#sub[Three weight sums]
Use the 34 cases of page 11, extending the stars through 350,000. Here $S=2^32$. In each row clip the indicated weights below at zero.

#align(center)[#gridtab(columns:(auto,auto),align:(left,right),
  [*Weight before clipping*],[*Bound*],
  [$ceil(321000S/p)-S$],[1,343,746,210,730,757],
  [$ceil(A/p)-R+L(p)+2$],[64,604,095,087,562,804],
  [$ceil(F/p)-Q+J(L(p)+2)-2 L(p)sum c_j k_(j p)$],[218,049,351,328,778,285,910])]
Take $A=4650000 L(10)$, $R=20L(10)$, $c=(8,4,2,1)$, $J=120$, $Q=407J L(10)$ and $F=321151Q$. Above the cutoff through $Y$, the real expressions are nonpositive. For the second row split once more at $10^6$. The first two bounds give the preliminary estimates on page 13 by summation. For the third bound $W$, a failure of @deficit requires
$ F-ceil(3F/10^9)-Q s-W-S sum c_j K_(j t)+J S(b_t-z_t)<0. $
The minimum left side is positive at 11,405,523,227,975. This proves @deficit. Finally $(p_(k-1)p_k)^27<10^13 N^16$ by the companion note, so $11 log_2 N<27H_u+44$. Apply @target-upper, $27 dot 5400000+44<11 dot 13280000$ and $2^83<10^25$ to finish. #h(1fr) $square$
#pagebreak()
#chapter[Evidence and the open case]
#eyebrow[VERIFICATION SCOPE]
This computational preprint states the finite inequalities and the reductions using them. The public supplement covers the 8,146-factor theorem, four special prime thresholds, a restricted height bound, the prime-pair test and the 375-factor calculation. The full numerical witnesses for the remaining interpolation and ranking computations are not included in this edition. Those computations were checked internally and require separate reproduction. They are outside the Lean claims.

#sub[What can be checked directly]
The Lean files Count8146, Largest, Second, Third, Fourth, Height and Pairs have their exact statements at the beginning. The C++ program in the support folder performs the 375-factor calculation. The result about 67,551 digits is a computational claim, not a formal consequence of the accompanying Lean files.

#sub[Which comparisons changed]
#link("https://mathdiscoveries.org/results/giuga")[Hughes, edition 7] reports 8,138 distinct prime factors. #link("https://arxiv.org/abs/2612.08266v1")[Grau and Sánchez Galán, version 1] report 65,320 digits, a prime above 721,282 and at least 151 distinct prime factors of the Carmichael exponent. Those results provided points of comparison. None of their computational tables was used as a proof input.

#sub[What remains]
For a counterexample one must meet @rows at every prime factor of the *same* product and have exactly $sigma(P)-m=1/N$. Approximate agreement with that identity leaves room for failures. The interval at $k=8146$ is still nonempty, and no upper bound for $k$ itself follows. A proof has to rule out all remaining counts, or a disproof has to exhibit one composite product satisfying every requirement.

#note[The archive index lists the formal statements and numerical checks. The remaining numerical witnesses are unavailable in this edition.]
