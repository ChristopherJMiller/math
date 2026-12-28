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

#show: proofnote.with("Two divisibilities and a trace at zero and one", "LARGE PRIME FACTORS", "Elementary argument")
#title[Two divisibilities and a trace at zero and one]
#caps[RESULT]
#callout[
Let $t$ be a positive integer. For every $epsilon>0$ there exists a constant $C_epsilon$, independent of $t$, such that the following holds. Let $2<=p<q$ be integers satisfying
$ p^2 divides 1+t(q-1)(p+q), quad p-1 divides (q-1)(1+t q^2). $
Then
$ p <= (2t)^(C_epsilon) q^(3/4+epsilon). $
]
= 1. Application to Agoh–Giuga
A composite counterexample $N$ would be squarefree. Every prime divisor $v$ would satisfy $v^2(v-1) divides N-v$. Indeed, reducing the power sum modulo $v$ gives zero unless $v-1 divides N-1$, and otherwise gives $-N/v$, which must equal $-1$ modulo $v$. These two conditions also rule out a repeated factor.

Take any two prime divisors $p<q$ and write $N=B p q$. Define
$ t=(B p-1)/(q(q-1)), quad R(X,Y)=1+t(Y-1)(X+Y), quad H(Y)=(Y-1)(1+t Y^2). $
Both $t$ and $B$ are positive integers. Thus $R(p,q)=p(B+t(q-1))$. Multiplying the expression in parentheses by $q$ gives $B q+B p-1$, divisible by $p$. Also $H(q)=p B q-1$. Thus the two divisibilities in the theorem hold.

Since $N=q+t q^2(q-1)>=t q^3/2$, for fixed $t$ the product $p q$ is $O_(t,epsilon)(N^(7/12+epsilon))$. Along any sequence with $t=N^(o(1))$, it follows that $p q<=N^(7/12+o(1))$ by first fixing $epsilon$ and then letting it tend to zero. The estimate imposes no bound on $t$ for a general solution.
= 2. Strategy and coefficient sizes
Fix $0<epsilon<1/4$ and choose a rational number $beta$ strictly between $1/(3/4+epsilon)$ and $4/3$. It is enough to show $p<=(2t)^C$ in the range $q<=p^beta$. All constants in the proof may depend on $beta$. The letter $C$ can increase a bounded number of times.

A polynomial is controlled if its degree is bounded in terms of $beta$ and its rational coefficients have numerators and denominators at most $(2t)^C$ in absolute value. These properties are preserved by a bounded number of arithmetic operations, including clearing denominators. In an underdetermined homogeneous linear system of bounded size with such coefficients a maximal nonsingular minor gives a controlled nonzero solution.
#pagebreak()
= 3. An equation containing all large solutions
Fix a sufficiently large integer $l$, depending only on $beta$. In $QQ[X,Y]$ take the linear span of
$ X^i Y^j, quad i,j>=0, quad i+beta j<8l. $
By summing over $j$ its dimension is $32l^2/beta+O_(beta) (l)$. Seek a nonzero polynomial $F$ in this span subject to two lists of linear conditions.

*Over zero.* Expand in $X^i R^j Y^k$ with $0<=k<2$. This is a basis by polynomial division in $Y$, since $R$ has degree two in $Y$ with constant leading coefficient $t$. Set to zero every coefficient with $i+2j<6l$. The number of conditions is at most
$ 2 sum_(j=0)^(3l-1) (6l-2j)=2(3l)(3l+1). $

*Over one.* Independently expand in $(X-1)^i H^j Y^k$ with $0<=k<3$. Set to zero every coefficient with $i+j<2l$. This costs at most $3(2l)(2l+1)/2$ conditions.

The total is $24l^2+O(l)$, strictly less than the dimension for large $l$ because $beta<4/3$. Both changes of basis cost a bounded number of rational operations. Take a controlled nonzero solution $F$, scaling so that both expansions have integral coefficients. The two divisibilities and coprimality give
$ p^(6l)(p-1)^(2l) divides F(p,q). $
The monomials bound $abs(F(p,q))$ by $(2t)^C p^(8l-delta)$ for a fixed $delta>0$. Consequently $p$ is polynomially bounded in $2t$ or $F(p,q)=0$.
= 4. Two ways to finish with a bounded degree
In the vanishing case choose a primitive irreducible factor $f$ over $QQ$ vanishing at the point. Its coefficients are controlled. Factor integrally by Gauss's lemma, then substitute $X=Z$, $Y=Z^L$ with $L>deg_X F$. This preserves the individual coefficients of each factor. All roots of the resulting product have modulus bounded by a fixed power of $2t$, by the elementary root bound. The leading coefficients of its integral factors are bounded by that of the product. Expanding in the roots bounds every coefficient.

If $f$ depends on $X$ alone, this same bound finishes the proof. Otherwise write $m=deg_Y f>=1$. If a second controlled polynomial $g$ vanishes at the point and is not divisible by $f$, the resultant in $Y$ is a nonzero controlled polynomial in $X$ vanishing at $p$. The root bound again finishes. The argument constructs such a second polynomial whenever the curve has an unwanted branch.
#pagebreak()
= 5. Branches at infinity
Choose a rational $gamma$ strictly between $beta$ and $3/2$ with reduced denominator larger than the degree bound of $f$. Give $X^i Y^j$ weight $i+gamma j$. Then $f$ has a unique highest monomial $X^a Y^b$, up to a constant.

Suppose $a>0$. For large fixed $L_0$ take as unknowns the coefficients of all ordinary monomials of weight below $L_0$ with $j<b$ or $i<a$. No nonzero combination is divisible by $f$, since each highest monomial of a multiple is divisible by $X^a Y^b$.

On the curve, allow negative powers of $X$. Replace each monomial with nonnegative weight and $j>=b$ by subtracting a scalar multiple of $X^(i-a)Y^(j-b)f$ to cancel it. All new terms have strictly smaller weight and nonnegative $Y$-exponents. The weight drops by at least the reciprocal of the denominator of $gamma$. Thus this procedure terminates with controlled coefficients.

The remaining terms of nonnegative weight have $0<=j<b$ and $0<=i+gamma j<L_0$, now with $i$ possibly negative. These comprise at most $b L_0+O(1)$ conditions. The system started with $(b+a/gamma)L_0+O(1)$ unknowns. For sufficiently large fixed $L_0$, a nonzero controlled combination eliminates every term of nonnegative weight. Scale the original combination to be integral. On the curve its value at $(p,q)$ has absolute value at most $(2t)^C p^(-delta')$ for some $delta'>0$, since $q<=p^beta$. Either $p$ is already bounded or the second polynomial required in Section 4 exists.

Thus the remaining case has $a=0$ and $b=m$. Scale $f$ to be monic in $Y$. The coefficient of $Y^j$ has $X$-degree at most $gamma(m-j)$. In particular the sum of its roots in $Y$ is affine in $X$. All these roots have size $O_(f) (abs(X)^gamma)$ for $abs(X)>=1$ by a root bound after rescaling $Y$.
= 6. Poles over finite coordinates
Let $y$ denote the class of $Y$ in $K=QQ(X)[Y]/(f)$. Unless the size bound already holds, the two elements
$ v=R(X,y)/X^2, quad w=H(y)/(X-1) $
are integral over $A=QQ[X]$. Suppose one of them, $V$, is not. Then its positive powers are linearly independent over $QQ$ modulo the vector space $A[y]$. Otherwise a dependence with leading coefficient one makes $V$ integral over $A[y]$, hence integral over $A$ because $f$ is monic.
#pagebreak()
Write the first $2m^2+1$ positive powers of $V$ in the basis $1,y, dots.c,y^(m-1)$ over $QQ(X)$. Subtract the polynomial part at infinity from each coefficient. In a linear combination of the remaining expressions, require the coefficients of $X^(-1),dots.c,X^(-2m)$ in each of the $m$ coordinates to vanish. There are at most $2m^2$ equations. A nonzero combination gives a nonzero element of $K$ by independence.

All calculations have controlled sizes, because the only denominators in $X$ needed for these expressions are bounded powers of $X$ or $X-1$. Scale the linear combination and all subtracted polynomials to integral coefficients. Its value at the point is an integer by the original two divisibilities. The absolute value is at most
$ (2t)^C p^(-2m-1+beta(m-1)), $
by putting the fractions over a common denominator and using $p-1>=p/2$. This gives the desired bound or a vanishing value. In the latter case, clearing denominators supplies a second polynomial nonzero modulo $f$ and Section 4 applies.
= 7. Comparing the two fibers
All $m$ complex roots $y_j(x)$ of $f(x,Y)$, counted with multiplicity, give bounded values of $v,w$ near 0 and 1 away from the poles of the displayed denominators. This follows from the monic equations of integrality, which hold on every branch by division by the monic $f$.

Put $Z_j=2y_j+x-1$. Their sum is affine in $x$. At zero,
$ Z_j^2=(1+x)^2-4/t+O_(f) (x^2). $
If $t!=4$, the number $1-4/t$ is not a rational square. Indeed an integral square $t(t-4)$ would yield a difference of squares equal to four with center $t-2$, forcing $t=4$ for positive $t$. Thus both conjugate roots at zero occur equally often. For positive $x$ tending to zero their groups retain their multiplicities. Writing $s^2=1-4/t$, the two expansions are $plus.minus(s+x/s)+O_(f) (x^2)$. Their sum across all roots is $O_(f) (x^2)$. At $t=4$ one has $Z_j=plus.minus sqrt(2x)+O_(f) (x^(3/2))$. Since the affine sum vanishes at zero, its ratio to $sqrt(2x)$ tends to zero. The integer imbalance of signs therefore vanishes for all sufficiently small $x$. The sum is $O_(f) (x^(3/2))$. In either case the affine sum is identically zero.

At one, $H(y_j)=0$, so every root is $1$ or $plus.minus upright(i)/sqrt(t)$. Their sum is zero. Real parts rule out 1. Hence $1+t y_j^2=O_(f) (x-1)$ near one and $v+t=O_(f) (x-1)$. The values of $(v+t)/(X-1)$ are bounded on all finite fibers and tend to zero at infinity since $2gamma<3$. Their elementary symmetric functions are rational in $x$, have no finite pole and vanish at infinity. All are zero. Thus $v=-t$, contradicting $R(p,q)>0$. #h(1fr) $square$
