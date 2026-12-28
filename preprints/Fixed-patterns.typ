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

#show: proofnote.with("Prime divisors at fixed gaps in Giuga’s congruence","LOCAL CONGRUENCES","Preprint")
#set text(size:11.9pt)
#title[Prime divisors at fixed gaps in\ Giuga’s congruence]

#caps[ABSTRACT]
A ninth-power lower bound holds for every fixed triple of prime divisors of a composite solution to Giuga’s congruence. More generally, the exponent $3k$ holds for every fixed arithmetic progression of $k$ prime divisors and for almost all fixed patterns of $k$ offsets. A valuation at two rules out the exceptional polynomial value in Yu’s interpolation argument for triples. Valuations at other primes give an explicit divisibility restriction on the last offset. The exponent $3k$ is optimal for the local integer conditions used here.

= 1. Introduction
Suppose a composite integer $N$ satisfies Giuga’s congruence
$ sum_(a=1)^(N-1) a^(N-1) equiv -1 mod N. $
For each prime $r$ dividing $N$, append the term $a=N$ and sum in blocks of $r$. By cyclicity of the nonzero residues, the sum modulo $r$ vanishes unless $r-1 divides N-1$, in which case it is $-N/r$. Thus $r-1 divides N-1$ and $N/r equiv 1 mod r$. In particular $N$ is squarefree and odd, since an odd prime factor forces oddness and $N$ cannot be a prime power.

Let $cal(H)={0=h_1<h_2<dots<h_k}$ consist of even integers, $k>=2$. Say the pattern occurs at $p$ if all the $r_i=p+h_i$ are prime divisors of $N$. The implied constant in $gt.double_(cal(H))$ may depend on all the offsets.
#callout[
*Theorem 1.* If $cal(H)$ occurs at $p$, then
$ N gt.double_(cal(H)) p^(3k) $
in each of the following cases.

+ The pattern consists of three terms.
+ The pattern is an arithmetic progression.
+ The last offset is sufficiently large relative to the preceding offsets, with no restriction on how those earlier offsets are spaced.
]
For fixed $k$, as $H$ grows, at most $H^(k-2+o(1))$ patterns with $h_k<=H$ can fail this bound. In fact, the possible exceptions share an explicit divisor condition. The constants are explicit once the interpolation coefficients are known. None of these conclusions ensures that a composite solution contains any prescribed pattern.
#pagebreak()
= 2. The exceptional interpolant
Yu #link("https://doi.org/10.5281/zenodo.24803880")[\[1, §§4–5\]] obtained exponent $2k+2$ for every fixed pattern and $3k$ for patterns built by adding successively distant offsets to a pair. For triples this leaves a possible polynomial of degree eight with positive leading coefficient. The argument tests the same interpolant arithmetically.

For integers $N>=1$, $p>=2$ assume only
$ r_i^2 (r_i-1) divides N-r_i quad (1<=i<=k). quad "(1)" $
The conditions in Section 1 imply (1) for the selected primes. Define
$ a_i=-h_i, quad b_i=a_i+1, quad A(X)=product_i (X-a_i), $
$ S(X)=A(X-1), quad F=A^2 S, quad m_i=A'(a_i). $
All $2k$ nodes are distinct. Set
$ alpha_i=1/(m_i^2 S(a_i)), quad gamma_i=1/(m_i A(b_i)^2), $
$ beta_i=-alpha_i (2 sum_(j!=i) 1/(a_i-a_j)+sum_j 1/(a_i-b_j)). $
Taylor expansion at the poles gives
$ 1/F=sum_i (alpha_i/(X-a_i)^2 + beta_i/(X-a_i)+gamma_i/(X-b_i)). $
In particular $sum_i (beta_i+gamma_i)=0$ by comparison at infinity. The polynomial $R$ of degree $<3k$ defined by
$ R/F=sum_i (alpha_i/(X-a_i)+gamma_i/(X-b_i)) $
satisfies $R(a_i)=0$ and $R'(a_i)=R(b_i)=1$. These properties determine it uniquely, since $F$ divides any difference.

Subtracting at $X=p$ gives
$ T:=(N-R(p))/(F(p))=sum_i (alpha_i (N-r_i)/(r_i^2)+beta_i N/r_i+gamma_i (N-1)/(r_i-1)). quad "(2)" $
The three multipliers are integers by (1). If $D$ clears the denominators of all the $alpha_i,beta_i,gamma_i$, then $D T in ZZ$. One may take
$ D=product_(i<j) d_(i j)^3 (d_(i j)^2-1)^2, quad d_(i j)=abs(h_i-h_j), $
by inspection of their formulas. If $T!=0$, then $abs(T)>=1/D$. Also $abs(R(p)/F(p))<=(3k)/p$ because $abs(alpha_i),abs(gamma_i)<=1$. Thus
$ T!=0, quad p>=6k D quad ==> quad N>= (F(p))/(2D)>=p^(3k)/(2^(k+1) D). quad "(3)" $
Bounded $p$ can be absorbed into the constant. It remains to rule out $T=0$.
#pagebreak()
= 3. Three offsets
Let $p$ be odd and $k=3$. Write $v=v_2$ on rational numbers, with $v(0)=infinity$. The valuations of the three pairwise differences are $s,s,r$ with $r>s>=1$. Indeed, after subtracting one offset and dividing all differences by their common power of two, exactly one pair has equal parity. Relabel so $v(a_1-a_2)=r$.

#callout[
*Proposition 2.* For three offsets and odd $p$, under (1) one has the exact identity
$ v_2(T)=1-2(r+s). $
]
*Proof.* There is a polynomial $C$ of degree below three with coefficients of odd denominator such that $A^2 C equiv 1 mod S$. Indeed multiplication by $A^2$ modulo the monic $S$ has odd determinant in the basis $1,X,X^2$, because $A$ and $S$ reduce to the coprime polynomials $X^3$ and $(X+1)^3$ modulo two. Write
$ 1=A^2 C+S E. $
The coefficients of $E$ also have odd denominator, by monic division. The proper rational function $C/S$ has precisely the simple pole terms $gamma_i/(X-b_i)$ by evaluation at each $b_i$. Consequently
$ T=(N-1)/(F(p))+(E(p))/(A(p)^2)-sum_i alpha_i/r_i. quad "(4)" $

The middle term in (4) has nonnegative valuation. Write $u_i=v(p-b_i)$ and take $j$ with $u_j$ maximal. Then $v(N-1)>=u_j$ by (1) and $u_i<=v(b_i-b_j)$ for $i!=j$. The first term therefore has valuation at least $-r-s$.

For the last sum, $v(m_1)=v(m_2)=r+s$, while $v(m_3)=2s$. All $r_i$ and $S(a_i)$ are odd. On multiplying the sum by $2^(2(r+s))$, the third summand vanishes modulo four. The other two are odd and congruent modulo four. Indeed the odd square factors in their denominators are one modulo four, and $a_1 equiv a_2 mod 4$ since $r>=2$. The scaled sum is two modulo four. This proves the identity, since $1-2(r+s) < -(r+s)$. #h(1fr) $square$

*Example.* For $cal(H)={0,4,6}$, the coefficient of $X^8$ in $R$ is
$ sum_i (alpha_i+gamma_i)=14297/3175200>0. $
At $p=7$ the three primes are $7,11,13$. The local conditions hold at $N=38179141$, whereas $R(7)=4820959/18$. Here $s=1$, $r=2$ and $v_2(T)=-5$. The further prime divisor $43$ fails the required test, since $N/43 equiv 23 mod 43$.
#pagebreak()
= 4. A test at an arbitrary prime
Fix a prime $ell$ and write $v=v_ell$. Suppose $v(a_i-b_j)>0$ and $v(beta_i)<0$ is strictly lower than the valuation of every coefficient in (2) except possibly $gamma_j$ and $beta_i$ itself. Then
$ v(T)=v(beta_i). quad "(5)" $
Indeed $v(beta_i+gamma_j)>v(beta_i)$ by the sum identity in Section 2. Also $r_i equiv r_j-1 mod ell$, and both must be units, since otherwise $ell$ divides both $N$ and $N-1$. Thus
$ N/r_i-(N-1)/(r_j-1) equiv 1/r_i mod ell. $
The combined contribution of $beta_i$ and $gamma_j$ has valuation $v(beta_i)$, and all the remaining contributions have higher valuation.

*First criterion.* Let $u=v(a_i-b_j)>0$. If $w$, the sum of valuations of all other unordered node differences, is below $u$, then (5) applies. In the denominator of $alpha_i$ the two copies of each difference in $m_i^2$ occur among the node differences, once each among the $a$’s and $b$’s. Hence $v(alpha_i)>= -(u+w)> -2u$. In the definition of $beta_i$ the summand $1/(a_i-b_j)$ has strictly least valuation, so $v(beta_i)=v(alpha_i)-u<= -2u$. The other $alpha$’s have valuations at least $-w$, the other $beta$’s and $gamma$’s at least $-2w$, except for $gamma_j$.

*Second criterion.* If the $a$’s are distinct modulo $ell$ and a unique cross difference $a_i-b_j$ has the largest valuation $u>0$, then (5) applies with $v(beta_i)=-2u$. Each $S(a_z)$ and each $A(b_z)$ has at most one nonunit factor, and the $m_z$ are units. The unique largest valuation therefore gives the required strict comparisons.

= 5. Adding a final offset
Fix the first $k-1$ offsets. To their $2k-2$ nodes append $1,2$. Let $M$ be the product of the absolute differences between all unordered pairs on this list, omitting just the zero difference between the added $1$ and $b_1$. Then
#callout[
*Proposition 3.* For $x=h_k$, the equality $N=R(p)$ implies $x+1 divides M$.
]
If $u=v(x+1)>v(M)$ at some prime, replacing $1,2$ by the actual nodes $-x,1-x$ preserves all the nonzero difference valuations, since each changes by a multiple of $ell^u$. The omitted difference now has valuation $u$. The first criterion gives $T!=0$, proving the proposition.
#pagebreak()
= 6. Counting the possible exceptions
For offsets at most $H$, Proposition 3 leaves at most $tau(M)$ choices of $x$ per initial segment, where $tau$ counts positive divisors. Since $M<=(H+2)^(O_k (1))$, this is at most
$ exp(O_k ((log H)/(log log H)))=H^(o(1)). $
Indeed, the prime factors at most $sqrt(log H)$ have at most $(1+O_k (log H))^sqrt(log H)$ combined exponent choices. The larger primes have total multiplicity $O_k ((log H)/(log log H))$, and $1+e<=2^e$.

There are at most $H^(k-2)$ initial segments. This proves the exception bound of Section 1. It also gives a vanishing exceptional proportion among admissible patterns, meaning patterns omitting at least one residue class at every prime. There are $gt.double_k H^(k-1)$ such patterns, since one may choose all offsets divisible by the product of primes through $k$.

= 7. Arithmetic progressions
Take any integer $m>=1$ and any positive $d$ divisible by every prime through $m+1$. The claim is $T!=0$ for any subset of the progression $cal(P)={0,d,2d,dots,m d}$ containing both endpoints. For a full progression of $k=m+1$ primes this suffices. If the step omits a prime $ell<=k$, one of the terms is divisible by $ell$, so $p<=k$.

Suppose $T=0$ for such a subset. Every prime $ell$ dividing $(m d)^2-1$ exceeds $m+1$ and does not divide $d$. The $a_i$ are distinct modulo $ell$. Exactly one of $m d-1,m d+1$ is divisible by $ell$, say to exponent $u$. The corresponding ordered pair of endpoints gives a difference $a_i-b_j=z_0 d-1$ with $z_0 in {-m,m}$. Any other cross difference divisible by $ell$ has the form $z d-1$ with
$ ell divides z-z_0, quad 0<abs(z-z_0)<=2m<ell^2. $
For $ell>2m$ there is no such difference. If $u>=2$, every such difference has valuation one. The second criterion in Section 4 therefore forces $ell<=2m$ and $u=1$. It follows that
$ (m d)^2-1 divides product_(m+1<ell<=2m, ell " prime") ell divides binom(2m,m). $
But $m d>=2^m$ by the elementary estimate in Section 8. As $binom(2m,m)<=4^m-2$ by omitting the two endpoints of the binomial expansion, this is impossible. This proves the progression assertion and completes the proof of Theorem 1.
#pagebreak()
= 8. An elementary estimate
Write $P(n)$ for the product of primes through $n$. Use
$ (n-1) P(n)>=2^(n-1) quad (n>=2). quad "(6)" $
For $n>=4096$ put
$ B=(n! floor(n/30)!)/(floor(n/2)! floor(n/3)! floor(n/5)!). $
In the prime factorization of $B$, each prime power $z<=n$ contributes zero or one to the exponent of its base. Indeed for $j=floor(n/z)$ the expression
$ j+floor(j/30)-floor(j/2)-floor(j/3)-floor(j/5) $
has period 30 and takes only the values zero and one, as checked on $0,dots,29$. Only bases up to $sqrt(n)$ contribute further terms, giving $B<=P(n)n^sqrt(n)$. Integrating the increasing logarithm gives $abs(log(floor(t)!)-(t log t-t))<=1+log t$ for $t>=1$. Thus
$ (log P(n))/n >= (log 2)/2+(log 3)/3+(log 5)/5-(log 30)/30-(5(1+log n))/n-(log n)/sqrt(n). $
The first four terms sum to more than $0.91$, and the two losses together are below $0.15$ at $4096$ and decreasing. These comparisons use $0.6931<log 2<0.6932$, $1.0986<log 3<1.0987$ and $1.6094<log 5<1.6095$, obtainable by truncating $2 sum_(j>=0) w^(2j+1)/(2j+1)$ at $j=24$ with $w=(a-1)/(a+1)$ for $log a$ and bounding the tail geometrically. This proves (6) in that range. For the remaining integers use the following loop with integer square roots.
#block(fill:mist,width:100%,inset:8pt)[
#set text(size:9.8pt)
```python
from math import isqrt
P = 1
for n in range(2, 4096):
    if all(n % j for j in range(2, isqrt(n)+1)):
        P *= n
    assert (n-1)*P >= 1 << (n-1)
```
]
= 9. Sharpness for the integer conditions
For any admissible pattern choose $p$ to avoid every $-h_i$ modulo each prime up to $h_k+1$. The Chinese remainder theorem gives an arithmetic progression of such $p$. Then the $r_i$ are pairwise coprime and coprime to every $r_j-1$, as any common prime divides a nonzero difference of absolute value at most $h_k+1$. Thus (1) has a positive solution at most $product_i r_i^2$ times the least common multiple of the $r_i-1$, hence at most $F(p)$. The same holds at every prime pattern with $p>h_k+1$. This proves sharpness for the local integer problem and makes no claim that any other prime divisor satisfies its congruence.

#caps[REFERENCE]
#block(above:3pt)[#set text(size:10.5pt)
\[1\] Yi Yu, #link("https://doi.org/10.5281/zenodo.24803880")[#emph[Giuga’s conjecture (Giuga, 1950), lower bounds from fixed prime-divisor patterns]], 3 December 2026. DOI 10.5281/zenodo.24803880.]
