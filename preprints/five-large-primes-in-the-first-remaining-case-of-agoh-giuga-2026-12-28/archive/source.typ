#set document(title: "Five large primes in the first remaining case of Agoh–Giuga", date: none)
#let ink = rgb("#142c37")
#let teal = rgb("#30465c")
#let pale = rgb("#f3f5f7")
#let label(body) = text(font: "Helvetica Neue", weight: "bold", size: 9pt, tracking: .6pt, fill: teal, body)
#set page(paper: "us-letter", margin: (x: 0.98in, top: 0.93in, bottom: 0.93in),
  header: [#label[NUMBER THEORY] #h(1fr) #label[AGOH–GIUGA #h(4pt) / #h(4pt) THE FIRST COUNT]],
  footer: [#line(length: 100%,stroke: (paint: teal, thickness: 0.5pt))
    #text(size: 8pt, fill: ink)[Generated primarily by Claude and ChatGPT #h(1fr) 28 Dec 2026 #h(1fr) Computational report #h(1fr) #context counter(page).display("1 / 1",both: true)]])
#set text(font: "Libertinus Serif", size: 11.6pt, fill: ink, lang: "en")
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

#let data(body) = text(size:10.2pt,fill:teal,body)
#let ev = math.op("lcm")
#let bound = $cal(B)$
#eyebrow[COMPUTATIONAL REPORT  /  28 DECEMBER 2026]
#text(size:24pt,weight:"bold",tracking:-.4pt,hyphenate:false)[Five large primes in the first remaining case of Agoh–Giuga]
#v(7pt)
For a composite integer $N$ satisfying Giuga’s power-sum congruence, write $k=omega(N)$ and list the prime factors in descending order $q_1>q_2>dots$. The companion factor bounds give $k>=8146$ and rule out the seven counts immediately following 8,146. This note examines the first remaining case.

#theorem[
 *Theorem.* If $k=8146$, the integer has at least *93,108 decimal digits*. The fifth prime satisfies $q_5>10^71.05$. More precisely,
 $ product_(i>=5, q_i>10^70) q_i/10^70>10^6. $ <product>
 The statements apply equally to Agoh’s Bernoulli congruence.
]

#sub[How many additional large factors are necessary?]
The first four factors are already known to exceed $10^4800,10^2200,10^750,10^220$ respectively. The product bound gives the following consequences for the rest.
#align(center)[#gridtab(columns:(auto,auto,auto),align:(center,center,right),
 [*Upper bound on $q_5$*],[*Furthest rank guaranteed above $10^70$*],[*Minimum digits of $N$*],
 [None],[$q_5$],[93,108],
 [$10^76$],[$q_6$],[93,191],
 [$10^73$],[$q_7$],[93,275],
 [$10^72$],[$q_8$],[93,358],
 [$10^71.5$],[$q_9$],[93,442],
 [$10^71.2$],[$q_10$],[93,525])]

For instance, if the fifth prime is at most $10^76$, it can contribute at most $10^6$ to @product. At least one further prime must exceed $10^70$.

#note[*Scope.* These necessary conditions do not eliminate the case $k=8146$. The arguments use exact integer certificates outside the earlier Lean results. The final page describes the proof data, the independent checks and the earlier results used as inputs.]
#pagebreak()
#chapter[The two divisibilities at each prime]
If $sum_(a=1)^(N-1) a^(N-1) equiv -1 mod N$, summing complete residue blocks at each prime $p divides N$ gives
$ p^2 divides N-p, quad p-1 divides N-1 . $ <local>
Conversely these conditions suffice, since the first forces squarefreeness. They imply that $N$ is odd and the support is normal, meaning that no member divides another member minus one. The earlier count proof shows that the reciprocal sum at $k=8146$ is $1+1/N$. Keep the original $N$ when testing all congruences.

Let $P$ be the 8,142 primes left after removal of the four largest, $A=product_(p in P)p$ and $b=A-sum_(p in P) A/p$. Put $q=q_4$, $r=q_3$, $s=q_2$ and $t=q_1$. The three positive integers $b,K=q b-A,J=r K-q A$ satisfy
$ 0<b/A<4/q, quad 0<K/A<3q/r, quad 0<J/A<2q r/s. $ <gaps>
For example $J/A=q r(1/s+1/t-1/N)$. The same unknowns occur at every step. Also, $b$ is odd and
$ p divides A, quad p^2 divides A+p b quad (p in P), $ <prefix>
by reducing $b$ modulo $p$.

#sub[From the largest prime to a height constraint]
By @local, $N=t+u t^2(t-1)$ for a positive integer $u$. Each prime $p!=t$ of $N$ must then satisfy
$ 1+u(t-1)(t+p) equiv 0 mod p^2. $ <lift>
Indeed subtract $p$ from $N$ and factor the result modulo $p^2$ by the unit $t-p$.

A previous computation forces 1,356 named primes. Using just the first 60, from 5 to 947, the discriminant of @lift must be a square modulo $p^2$. In particular $u$ is a unit at $p$ and $u(u-4)$ is a square modulo $p$. The simultaneous residue calculation below $1,024,550,625,280$ leaves only $u=4$. At $p=5$ a zero discriminant modulo 5 must lift to zero modulo 25, which requires $u equiv 14 mod 25$. Hence
$ u>=1024550625280, quad N>10^12 t^3. $ <cube>
#pagebreak()
#chapter[Keeping the cost of large factors]
Let $m$ count primes of $P$ above $10^12$. First establish
$ log_10 N > 93023.88+83.49m. $ <height>
The six degree-16 tables of the earlier height proof were evaluated at $2^308940$. That proof implies $N>2^308940$ and uses each term $V_c/p-R_c$ in a weighted sum, where
$ V_c=8289344744278954574400000, quad R_c=24017058201083717952. $
For large $p$ the term was bounded above by zero. The bound improves to $ceil(V_c/10^12)-R_c$ for each of the $m$ primes. As the height rises from 308940 to $log_2 N$, the binary cost of a degree-16 table rises by at most $16(log_2 N-308940)$, by homogeneity. Thus the same certified inequalities yield
$ log_2 N > 308940+frac(6810501194004017062+m(R_c-ceil(V_c/10^12)),2 dot 10^4 dot 2^32 dot 1008). $
Converting to decimal gives @height. This step has no upper cap on any prime.

#sub[Controlling the other 8,142 primes]
Since $q>10^220$, the sum of the reciprocals over $P$ exceeds $1-4 dot 10^(-220)$. Among the 1,356 prescribed primes it suffices to use
$ 5,7,13,17,19,23,37,59,67,73,83,89. $
The prime 3 is absent. Sieve the primes between 5 and 390000, removing those congruent to one modulo a required prime. Select the least available prime as centre of a star, group with it the remaining primes congruent to one modulo it, and repeat. This gives 9,671 centres and 4,811 leaves.

In any star the chosen support may contain its centre or some of its leaves. Therefore the sum of real weights on the support is bounded by the sum over stars of the larger of the centre weight and the sum of the positive leaf weights. Denote this upper bound by $Z(w)$. The weights $max(0,ceil(10^12(321000/p-1)))$ leave a surplus of $7295150950849$ over $10^12(321000-8142)$. Each prime above $10^12$ costs at least $10^12-321000$. This proves $m<=7$.
#pagebreak()
#chapter[Restricting the first three omitted primes]
First suppose $q_5<=10^76$. Three bounds suffice for the first two covers. For $j=0,1,2$, let $L_j=1,q,q r$ respectively. Set
$ X=-A L_j, quad Y=A L_j (1-sum_(p divides A L_j) 1/p), quad z=log_10 L_j. $
The pair is primitive since $Y equiv -A L_j/p mod p$ at every prime divisor of $A L_j$. It obeys $X equiv p Y mod p^2$ there and $0<Y<(4-j) A L_j/q_(4-j)$.

#sub[Two degree-15 forms at each of 216 scales]
For each of two lists of orders $k_0(p),k_1(p)$ the supplied homogeneous polynomial, after removal of its fixed factor, is divisible by the product of $p^(2k_i(p))$ over $p in P$. Verification uses Taylor expansion on $X=p Y+p^2 Z$ and a separate prime at which the polynomial has no projective root. A witness of binary height $h_i$ at scale $E$ bounds the corresponding product by $2^(h_i) max(abs(X)2^(-E),Y)^15$.

The star estimate with the individual cap gives
$ sum_(p in P)(45-4k_0(p)-2k_1(p))log_10 p<= -174346486704919843624/10^14. $ <scalar>
Take the first polynomial twice and the second once. The upper bound @scalar plus $(2h_0+h_1) log_10 2$, divided by 45, defines $c$. Then $max(abs(X)2^(-E),Y)/A>=10^(-c)$. Whenever $z<E log_10 2-c$, this implies $Y/A>=10^(-c)$ and $log_10 q_(4-j)<c+z+log_10(4-j)$.

#sub[Complete coverage of the scales]
The first scale $E=7430$ handles $z=0$. The other scales $9172+276i$ for $0<=i<=214$ cover $220<=z<=9120$ by overlapping intervals using the inequality just derived. The resulting simultaneous bounds are
$ q<10^2237, quad r<10^2279 q^2, quad s<10^2279(q r)^2. $ <scalar-res>
The first two put $log_10(q r)<8990$. The standalone checks cover all 432 polynomials and every interval endpoint.
#pagebreak()

#chapter[Two successive differences in one polynomial]
Use binary logs $Q=log_2 q,R=log_2 r,S=log_2 s,H=log_2 A$ and $ell=log_2 10$. A polynomial in list $i$ has degree $d_i$ in the homogeneous pair $(A,b)$. Its other variables are $q,r$. At a fixed power $q^j r^k$ use the span of $A^(d_i-u)b^u q^j r^k$ for $0<=u<=M_(j k)$. The digits in each table entry give successive $M_(j k)$ for $j=0,1,dots$.

#align(center)[#gridtab(columns:(auto,auto,auto,auto,auto,auto,auto),align:(center,center,center,center,center,center,center),
 [*List*],[*Degree*],[$k=0$],[$k=1$],[$k=2$],[*Dimension*],[*Witnesses*],
 [0],[8],[5678],[5678],[5678],[90],[77],
 [1],[9],[6789],[7899],[–],[71],[82],
 [2],[9],[67899],[67899],[–],[88],[92])]

#sub[How the arithmetic tests work]
Each witness is an integer combination of forms constructed to make
$ product_(p in P) p^(rho_(i p)) divides F_i (A,b,q,r). $ <assigned>
The orders $rho_(i p)$ are fixed across each list. For detail, in one slice put $M=M_(j k)$, $d=d_i$ and use $A^(d-M)G(U,V)$ times a rational constant, where $U,V$ are integral linear forms in $A,b$ and $G$ is homogeneous of degree $M$. The constant is $product_(rho_p>=d) p^(rho_p-d-M)$. All coefficients after scaling are checked to be integral.

For $rho_p>=d$, both linear forms vanish modulo $p^2$ at @prefix. The total exponent is at least $(d-M)+2M+(rho_p-d-M)=rho_p$. For $rho_p<d$ only $e=M+rho_p-d$ further powers are needed when $e>0$. Check that $U equiv z V mod p^2$ at @prefix and that the coefficient of $T^l$ in $G(z+T,1)$ is divisible by $p^(e-2l)$ for all $2l<e$. Expansion in powers of $U-z V$ proves @assigned.

All raw monomials at the actual point are odd. The raw coefficient sum is required to be odd in each witness. Therefore no witness can vanish. The search need not supply any optimality or rank guarantee for the matrices used to form the combinations.
#pagebreak()
#chapter[Why triangular regions suffice]
In each column put $a=min(u,j)$, $c=min(u,j,k)$. Replace the raw monomial by
$ A^(d-u)b^(u-a) q^(j-a)r^(k-c) K^(a-c) J^c. $
Expanding $K,J$ from page 2 gives the old monomial plus terms of smaller $j+k$, all still in the span. Thus the change of basis is integral and unit triangular. By @gaps each new monomial divided by $A^d$ has binary log bounded above by
$ L-X Q-Y R-c S, quad (X,Y)=(u-j-a,a-k-c), $
where $L=ceil(log_2 (4^(u-a) 3^(a-c) 2^c))$. Each supplied row uses a calibration $(Q_0,R_0,S_0)$ of sum 70524. The checker returns integers $h$ for each term such that the absolute coefficient times $2^(L-X Q_0-Y R_0-c S_0)$ is below $2^h$.

#sub[Using a common height bound]
For $H+Q+R+S>70524+H_*$ the log of the absolute term after division by $A^d$ is therefore bounded by
$ h+(c-X)(Q-Q_0)+(c-Y)(R-R_0)+c(H-H_*). $ <term>
There are fewer than $2^7$ terms per row. Thus seven plus the largest of @term gives an upper log bound for the full normalized polynomial. Compare with the lower bound from nonvanishing and @assigned.

#sub[What a certificate covers]
After eliminating $H$ by the star bounds on the support, the resulting upper estimate uses positive combinations of maxima of affine functions of $Q,R$. These are convex. Use a fixed choice of witnesses and weights for a whole triangle. If the estimate contradicts the lower bound at its three vertices, it does so throughout that closed triangle.

#align(center)[#image("cover.svg",width:94%)]
#data[The 408 triangles of the first cover. Darker regions required more subdivisions. The axes show the binary logarithms of the third and fourth largest primes, on different scales.]
#note[*Geometry check.* A tree starts at the stated outer triangle. A split bisects a longest side at its exact midpoint and joins that midpoint to the opposite vertex. Every leaf is checked using rational coordinates and the same choices at all three vertices. Thus neither the sampling grid used in discovery nor a floating-point plot enters the coverage proof.]
#pagebreak()
#chapter[The first two complete exclusions]
In the first comparison suppose $q_5<=10^62$. From $N>10^93000$ and @cube,
$ H+Q+R+S>62004ell. $
The star calculation bounds $H<41199.244ell$. Combine this with @scalar-res to put $(Q,R)$ inside the closed triangle
$ Q<=7574, quad R<=7574+2Q, quad Q+R>=20512. $ <outer>
Use $H_*=62004ell-70524$, and in each witness let $G_i$ be seven plus the maximum of @term without its final $c(H-H_*)$. Combining @assigned with the upper estimates using weights $v=(32670,37985,54120)$, set
$ E=sum_i v_i d_i, quad B=2v_0+v_1+v_2, quad T_p=sum_i v_i rho_(i p). $
Since the largest $c$ values in the three lists are $2,1,1$, respectively, any solution would require
$ 0<sum_i v_i G_i+max_(beta in {0,B}) lr({ sum_(p in P) (E+beta-T_p) log_2 p-beta H_* }). $ <ineq>
Both expressions in braces are bounded on the same support by the star method. For $q_5<=10^62$, a weighted sum of $G_i$ at most 140147728660 is enough for a contradiction. The first tree checks this on all 408 triangles. Hence $q_5>10^62$ and $m>=1$.

#sub[Charging large primes against the total size]
By @height and @cube the stronger inequality
$ H+Q+R+S>(62019.90+55.66m)ell $ <with-m>
holds. Now suppose $q_5<=10^70$. The star bound $H<41260ell$ and $m>=1$ put the log pair in @outer once again. Take $H_*=(62019.90+55.66m)ell-70524$ in @ineq. For each prime over $10^12$, the extra subtraction $55.66 beta ell$ makes it possible to treat the longer range. The new sufficient threshold is 140141888182. The second tree uses 519 triangles and proves $q_5>10^70$.

#note[Both calculations use the same 251 witnesses. The gains on page 3 already give $log_10 N>93107.37$ since $m>=1$.]
#pagebreak()
#chapter[From one prime to a geometric mean]
Fix $m$ and use the exponent $a_m$ of its row in the table. Suppose, towards a contradiction, that
$ sum_(p in P, p>10^12) log_2 p<=m a_m ell. $ <trial>
No individual upper bound on $q_5$ is assumed in this step.

#align(center)[#gridtab(columns:(auto,auto,auto,auto,auto,auto),align:(center,right,right,right,right,right),
 [$m$],[$a_m$],[*Upper $Q$*],[*Triangles*],[*Depth*],[*Least slack*],
 [1],[76],[7,429],[2,687],[25],[1.056545],
 [2],[73],[7,409],[2,716],[23],[3.328418],
 [3],[72],[7,387],[2,521],[23],[1.931383],
 [4],[71.5],[7,365],[2,252],[24],[1.433521],
 [5],[71.2],[7,342],[2,023],[20],[5.990072],
 [6],[71.05],[7,317],[2,038],[21],[0.236628],
 [7],[71.05],[7,288],[2,876],[33],[0.436445])]
#data[Slack is expressed in weighted binary logs divided by 54,170 and rounded down.]

#sub[Replacing an individual cap by the sum in the trial]
For a scale $F=2^48$ use integers $L(p)<=F log_2 p<=L(p)+2=L^+(p)$. With nonnegative charges $T_p$ supported through 390000, choose positive integer prices $U,V$ and put $w(p)=ceil(U/p)-V+E L^+(p)-T_p L(p)$. Then
$ F sum_(p in P)(E-T_p) log_2 p &<=Z(w)+(8142-m)V-U+1 \
   &quad +m ceil(U/10^12)+ceil(E m a_m L^+(10)). $ <fixed-m>
Indeed the added prices $U/p-V$ use $sum 1/p>1-4 dot 10^(-220)$ with $4U<10^220$. The range from 390000 to $10^12$ contributes at most zero by the two checks at $10^9$ and $10^12$. The sum above $10^12$ is bounded by @trial.

Using @fixed-m with $E=45$ and $T_p=4k_0(p)+2k_1(p)$ recovers @scalar. This is the only use of the individual cap in that argument. Testing the first scale separately also sharpens $Q$ as recorded above. With $H<(41260+6m)ell$ by @fixed-m, it follows that $R<=7571+2Q$ and $Q+R>=20512$ from @with-m.
#pagebreak()

#chapter[Using the signed height adjustment]
The last step uses the actual third-coordinate exponent in each term of @term. For each $m$, set $H_*=(62019.90+55.66m)ell-70524$. For a chosen triple of positive multipliers $v_i$, keep the definitions $E=sum_i v_i d_i$, $B=2v_0+v_1+v_2$ and $T_p=sum_i v_i rho_(i p)$.

In each witness choose a term maximizing @term. Let $c_i$ be its third-coordinate exponent and $beta=sum_i v_i c_i$. The sum of the support contributions with this selection is
$ sum_(p in P)(E+beta-T_p)log_2 p - beta H_*. $
This expression is affine in $0<=beta<=B$. Use @fixed-m at the endpoints with the corresponding coefficients $E$ and $E+B$, and allow different prices at the two ends. Let $C_0,C_1$ bound the two endpoint values after multiplication by $F=2^48$. Define
$ delta=ceil((C_1-C_0)/(B F)), quad W=floor(-C_0/F). $
By linear interpolation, an upper bound for the support contribution is $-W+beta delta$. Since $beta>=0$, rounding $delta$ upward is always valid, even when $delta<0$.

#sub[The final check on each triangle]
A contradiction follows if
$ sum_i v_i max_("terms of " i) lr({7+h+(c-X)(Q-Q_0)+(c-Y)(R-R_0)+c delta})<=W. $
The chosen maximum on the left bounds the value at the term originally selected for @term. The left side is convex in $Q,R$, so again three vertex comparisons suffice. A choice of one triple of multipliers and one witness per list is held fixed over the entire triangle.

There are 22 available multiplier triples for each $m$. All 154 pairs of price calculations were checked. The trees in the preceding table cover all seven outer triangles, using a total of 17,113 leaves. This refutes @trial in every case. In particular the geometric mean of the $m$ largest elements of $P$ exceeds $10^(a_m)$.

Since $m(a_m-70)>=6$, the product of $p/10^70$ over these $m$ primes exceeds $10^6$. Removing any factors at most one preserves the strict inequality, giving @product. #h(1fr) $square$
#pagebreak()
#chapter[How far apart must two solutions be?]
Now remove the first five factors. The remaining 8,141 primes still have reciprocal sum greater than $1-5 dot 10^(-62)$. The spacing argument applies without an upper bound on $q_5$ because its only additional premise, $q_5>10^62$, has been proved.

#theorem[
 *Spacing at this count.* Two distinct solutions of this count differ by more than $10^91751$. Every interval of length $10^93022$ contains at most six. For any real interval of length $H$ the number in it is less than
 $ 10^238+H dot 10^(-94974). $
]
For a set $T$ of retained primes the two rows of @local prescribe one class modulo $(product T)^2 ev_(p in T)(p-1)$. Normality makes the two factors of the modulus coprime. To account for overlap, order the eligible primes and let $b_p$ be the factor by which the running least common multiple increases at $p$. Then $product_(p in T)b_p$ divides the least common multiple over $T$ itself. Each power level of each prime is assigned at most once.

#sub[Using the product of all pairwise differences]
For $s$ candidate integers let $h_p$ count the retained supports containing $p$. Each pair sharing $p$ agrees modulo $p^2$ and $p-1$. Thus
$ log_10 product_(i<j) abs(N_i-N_j)>=sum_p binom(h_p,2)log_10(p^2 b_p). $
The sum on the right may be restricted to a finite cutoff. On a star where the centre occurs $h$ times, each leaf occurs at most $s-h$ times. Using the mass bound for each of the $s$ supports gives an integer maximization per star. The verified lower bounds on the log of the geometric mean distance are
#align(center)[#gridtab(columns:(auto,auto,auto,auto,auto),align:center,
 [*Number of solutions*],[2],[3],[7],[100],
 [*Strict lower bound*],[91,751],[92,459],[93,022],[93,335])]
The interval statement for general $H$ comes from counting allowed supports below 450,000 and summing the reciprocals of their moduli separately. At least 1,372 individual prime factors have been proved compulsory by the accompanying calculation. They and the forced shifts prescribe a common 13,654-digit modulus.
#pagebreak()
#chapter[The evidence behind the proof]
This preprint records the proof strategy and the numerical comparisons required for it. Full certificates for the interpolation and coverage calculations are not included in this edition. The assertions depending on them are reported as computational results awaiting external replication.

#sub[Inputs and numerical checks]
The count and the four prime thresholds can be checked from the accompanying Lean sources. For the remaining calculations one needs the compulsory prime lists, six height polynomials, the scalar polynomial tests, the mixed divisibility certificates, the coverage triangles and the geometric-mean branches. The public Lean proofs do not cover these steps.

#sub[What is verified]
Two implementations checked all 251 mixed witnesses. The first multiplies matrices with certified bounds on discarded low bits. The other expands each polynomial with full integer arithmetic. It confirmed all the recorded bounds, including 20,848 individual coefficient estimates. The two implementations checked the final 17,113 triangles separately.

The earlier 8,146 lower bound and four large-prime thresholds have independent statement locks and Lean receipts. The arithmetic arguments in this note are outside those receipts. The finite tests use no hypothesis about zeros of zeta functions or conjectures on heights.

#note[*What remains.* These are necessary conditions. The allowed size interval at exactly 8,146 factors is still nonempty. The number of factors still has no upper bound in this argument.]
