#set document(title: "Kaplan's conjecture on lines in ternary space is true", author: "BIOS × Delirium Research Lab")
#let ink=rgb("#122436")
#let dark=rgb("#153956")
#let accent=rgb("#006b64")
#let light=rgb("#e7f3f1")
#let grey=rgb("#536779")
#let linec=rgb("#c3d5dd")
#let sans="Helvetica Neue"
#let serif="Libertinus Serif"
#let label(body)=text(font:sans,size:8.4pt,weight:"bold",tracking:0.45pt,fill:accent,body)
#let rule()=line(length:100%,stroke:0.55pt+linec)
#set page(paper:"a4", margin:(top:23mm,bottom:22mm,left:24mm,right:24mm),
  header:context [#set text(font:sans,size:8.5pt,fill:grey)
    #text(weight:"bold",fill:dark)[BIOS × DELIRIUM] #h(5pt) / #h(5pt) Combinatorics
    #h(1fr) Research note #h(5pt) · #h(5pt) 1 January 2027
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    Kaplan’s conjecture on lines in ternary space #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10.7pt,lang:"en",fill:ink)
#set par(justify:true,leading:0.68em,spacing:0.9em)
#set math.equation(numbering:none)
#show math.equation.where(block:true):set block(above:0.75em,below:0.75em)
#show link: set text(fill:accent)
#let sec(t) = block(above:1.45em,below:0.6em)[#text(font:sans,weight:"bold",size:12.5pt,fill:dark,t)]
#let theorem(a,b) = block(width:100%,fill:light,inset:(x:11pt,y:9pt),stroke:(left:2pt+accent),above:10pt,below:11pt)[#text(fill:accent,weight:"bold")[#a] #b]
#let proof(body) = [#text(style:"italic")[Proof.] #body #h(1fr) $square$]
#let run(body)=text(font:"Menlo",size:8.5pt,fill:dark,body)
#let head(..args) = table.header(..args.pos().map(t=>table.cell(fill:dark)[#text(font:sans,weight:"bold",size:9pt,fill:white,t)]))
#set table(stroke:(x:none,y:0.48pt+linec),align:left+horizon,inset:(x:6pt,y:5.2pt))
#show table: set par(justify:false)
#show table: set text(size:10.4pt)

#let F3 = $bb(F)_3$
#label[COMBINATORICS   /   FINITE GEOMETRY]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[More properties never give\
more SETs]
#v(4pt)
#text(size:13pt,fill:dark)[A proof of Kaplan's conjecture on lines in ternary space]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

A card of the game SET has four properties with three possible values each. So a card is a point of the four-dimensional space over the field #F3 with three elements, and a SET is a line in this space. How many SETs can there be among $n$ cards, and does it help if the cards have more properties? Kaplan conjectured in 2012 that it does not [1]: the largest number of lines among $n$ points is the same in all spaces that have room for $n$ points. Luna, Ganesh and Stevens [2] proved this for $n<=27$ in December 2026 and announced a second paper on the maxima in dimension 4 for $28<=n<=81$. We prove it for all $n$. We also show that a set with the largest number of lines always lies in an affine subspace of the smallest possible dimension. The proof is elementary and does not use a computer. We have verified it in Lean 4. In Section 5 we list the largest numbers of SETs for every number of cards from the usual deck of 81 cards.

#sec[1. The result]

We write $bb(F)_3^d$ for the $d$-dimensional space over #F3. Three different points $x,y,z$ form a _line_ if $x+y+z=0$. For $0<=n<=3^d$ let $f_d (n)$ be the largest number of lines contained in a set of $n$ points of $bb(F)_3^d$.

#theorem[Theorem 1.][Let $n>=1$, and let $k$ be the smallest integer with $3^k>=n$. Let $d>=k$, and let $S$ be a set of $n$ points of $bb(F)_3^d$ that contains $f_d (n)$ lines. Then the affine span of $S$ has dimension $k$. In particular $f_d (n)=f_k (n)$ for all $d>=k$.]

For $n>=1$ the last statement is Conjecture 2012.1 in [1], which appears there again as Problem 2015.6. The conjecture is stated for $n>=0$, but $ceil(log_3 n)$ is not defined for $n=0$. In this case the maximum is 0 in every dimension.

#sec[2. Counting triples]

Let $S$ be a set of $n$ points. Let $T(S)$ be the number of ordered triples $(x,y,z)$ of points of $S$ with $x+y+z=0$, where equal entries are allowed. If two entries are equal, then all three are. So $T(S)$ is $n$ plus six times the number of lines in $S$. Since $x$ and $y$ determine $z$, we have $T(S)<=n^2$. Let $F_d (n)=n+6f_d (n)$ be the largest value of $T$ for $n$ points of $bb(F)_3^d$. It does not decrease when $d$ or $n$ grows.

A _hyperplane_ is an affine subspace of dimension $d-1$. A non-constant affine function $phi: #F3 ^d -> #F3$ cuts $S$ into three _levels_, the sets where $phi$ has the values 0, 1 and 2. They lie in three parallel hyperplanes.

#theorem[Lemma 2.][Let $S$ be a set of $n>=1$ points of $bb(F)_3^d$ and $V=3^d$.

(a) $T(S)=n^2$ holds exactly if $S$ is an affine subspace.

(b) If $n=V-m$, then $T(S)<=V^2-3V m+3m^2$.

(c) If an affine function cuts $S$ into levels $S_1,S_2,S_3$ of sizes $a>=b>=c$, then $T(S)<=T(S_1)+T(S_2)+T(S_3)+6b c$.

(d) If $n<V$ and every hyperplane contains at most $n-t$ points of $S$, then $T(S)<=n^2-3/2 n(1-n\/V)t$.]

#proof[(a) If $S$ is an affine subspace, then $-x-y in S$ for $x,y in S$. Conversely let $T(S)=n^2$. We may translate $S$ so that $0 in S$. Then $x in S$ gives $-x-0 in S$, and $x,y in S$ gives $x+y=-(-x)-(-y) in S$. So $S$ is a linear subspace.

(b) Let $D$ be the complement of $S$. There are $V^2$ triples of points with sum zero. In $V m$ of them $x$ lies in $D$, and in $m^2$ of them $x$ and $y$ lie in $D$. The same holds for the other positions. So $T(S)=V^2-3V m+3m^2-T(D)$.

(c) On a line the three values of $phi$ have sum zero, so they are all equal or all different. Lines of the first kind are contained in a level. A line of the second kind is determined by its points in $S_2$ and $S_3$, so there are at most $b c$ of them, and each gives six triples.

(d) Let $omega$ be a primitive third root of unity. For a linear function $ell$ put $z_ell=sum_(x in S) omega^(ell(x))$. Since $sum_ell omega^(ell(x))$ is $V$ for $x=0$ and 0 otherwise, $sum_ell |z_ell|^2=V n$ and $sum_ell z_ell^3=V T(S)$. Let $ell eq.not 0$, and let $a,b,c$ be the sizes of its levels with $a$ the largest. Multiplying $z_ell$ by a third root of unity or replacing it by its conjugate changes neither $|z_ell|$ nor the real part of $z_ell^3$. So we may take $z_ell=a+b omega+c overline(omega)$. Its real part is $a-(b+c)\/2=(3a-n)\/2=:rho>=0$, and with the imaginary part $sigma$ we get
$ "Re" z_ell^3=rho^3-3rho sigma^2<=rho(rho^2+sigma^2)=rho |z_ell|^2, quad rho<=(3(n-t)-n)/2=n-3/2 t. $
We add this over all $ell eq.not 0$ and use $z_0=n$. The result is $V T(S)-n^3<=(n-3/2 t)(V n-n^2)$, which is the claim.]

#sec[3. Two levels next to a full hyperplane]

In this section $k>=2$ is fixed and $h=3^(k-1)$. So a hyperplane of $bb(F)_3^k$ has $h$ points. For $0<=u<=2h$ let
$ G(u)=max{F_(k-1)(b)+F_(k-1)(c)+6b c : b+c=u, 0<=b,c<=h}. $

#theorem[Lemma 3.][(a) $F_k (h+u)>=h^2+G(u)$ for $0<=u<=2h$.

(b) $G(0)=0$, $G(1)=1$, $G(u)<=2u^2$, and $G(u)>=3/2 u^2$ for $u>=2$.

(c) $G(u+delta)<=G(u)+9/2 u delta+5/2 delta^2$ for integers $delta>=0$ with $u+delta<=2h$.

(d) Let an affine function cut a set $S$ of $h+u$ points into levels of sizes $h-delta>=b>=c$ with $delta>=1$, and suppose that $T$ of each level is at most $F_(k-1)$ of its size. Then $T(S)<=h^2+G(u)+delta(-3h+9/2 u+11/2 delta)$.]

#proof[(a) Take a whole hyperplane of $bb(F)_3^k$ and in the two parallel ones sets of $b$ and $c$ points for which $T$ is largest. A point in one and a point in the other determine a line whose third point lies in the full hyperplane.

(b) The upper bound follows from $b^2+c^2+6b c=2u^2-(b-c)^2$. For the lower bound take $b$ and $c$ as equal as possible and use $F_(k-1)(b)>=b$. This gives at least $u+6 dot (u^2-1)\/4=3/2 u^2+u-3/2$.

(c) Let $b>=c$ with $b+c=v>=1$ give the value $G(v)$, and remove a point from the larger of the two sets. It lies on at most $(b-1)\/2$ lines of this set, so $T$ of the set drops by at most $1+3(b-1)$, and $G(v)-G(v-1)<=3b-2+6c<=9/2 v-2$. Adding this for $v=u+1,...,u+delta$ gives $G(u+delta)-G(u)<=9/2 u delta+9/4 delta^2+1/4 delta$.

(d) By Lemma 2(b), in dimension $k-1$, the largest level contributes at most $h^2-3h delta+3delta^2$. The other two levels and the lines that meet all levels contribute at most $G(u+delta)$. Now use (c).]

#theorem[Lemma 4.][Let $S$ be a set of $n=h+u$ points of $bb(F)_3^d$ with $0<u<2h$, $d>=k$ and $T(S)>=h^2+G(u)$. Let $n-t$ be the largest number of points of $S$ in a hyperplane, and $r=u\/h$.

(a) If $u=1$, then $t<=1$.

(b) If $u>=2$ and $d=k$, then $t\/h<=(4r-r^2)\/((1+r)(2-r))$.

(c) If $u>=2$ and $d>k$, then $t\/h<=(12r-3r^2)\/((1+r)(8-r))$.

If $d>k$, then $t<=3/4 h$ in all cases.]

#proof[By Lemma 2(d) we have $3/2 n(1-n\/V)t<=n^2-h^2-G(u)$. For $u=1$ the right-hand side is $2h$, and $1-n\/V>=1-(h+1)\/(3h)=(2h-1)\/(3h)$. So $t<=4h^2\/((h+1)(2h-1))<2$, because $h>1$. For $u>=2$ the right-hand side is at most $2h u-u^2\/2$ by Lemma 3(b), hence $t<=(4h u-u^2)\/(3n(1-n\/V))$. Now $n=h(1+r)$, and $1-n\/V$ is $(2-r)\/3$ for $d=k$ and at least $1-(1+r)\/9=(8-r)\/9$ for $d>k$. The bound in (c) is at most $3/4$, because $9r^2-27r+24>0$ for all $r$. For $u=1$ we have $t<=1<3/4 h$.]

#theorem[Lemma 5.][$F_k (h+u)=h^2+G(u)$ for $0<=u<=h\/3$.]

#proof[Let $S$ be a set of $h+u$ points of $bb(F)_3^k$ with $T(S)=F_k (h+u)$. By Lemma 3(a) it is enough to show $T(S)<=h^2+G(u)$. This is clear for $u=0$. Let $u>=1$ and let $t$ be as in Lemma 4. A hyperplane has only $h$ points, so $t>=u$. If $t=u$, then $S$ contains a hyperplane, and Lemma 2(c) gives the claim. Let $t=u+delta$ with $delta>=1$. Then $u>=2$ by Lemma 4(a), and by Lemma 4(b)
$ delta/h<=(4r-r^2)/((1+r)(2-r))-r=(2r-2r^2+r^3)/(2+r-r^2). $
For $0<=r<=1/3$ the numerator is increasing and at most $13/27$, and the denominator is at least 2. So $delta\/h<1/4$. We cut $S$ by a hyperplane with the largest number of points and its two parallels. The levels lie in spaces of dimension $k-1$, and Lemma 3(d) gives $T(S)<=h^2+G(u)+delta h(-3+3/2+11/8)<h^2+G(u)$.]

#theorem[Lemma 6.][If $a>=4/3 h$, $1<=t<=3/4 h$ and $a+t<=3h$, then $F_k (a+t)>F_k (a)+2t^2$.]

#proof[Let $h<=x<3h$, and let $S subset #F3 ^k$ be a set of $x$ points with $T(S)=F_k (x)$. No hyperplane contains more than $h$ points of $S$, so Lemma 2(d) with $t=x-h$ and $V=3h$ gives $x^2-T(S)>=x(3h-x)(x-h)\/(2h)$. The left-hand side is the number of ordered pairs of points of $S$ whose third point lies outside $S$. There are $3h-x$ points outside, so one of them, $p$, is the third point for at least $x(x-h)\/(2h)$ ordered pairs. Adding $p$ to $S$ gives the new triple $(p,p,p)$ and three new triples for each of these pairs. Hence
$ F_k (x+1)-F_k (x)>=1+(3x(x-h))/(2h). $
At $x=4/3 h$ the last fraction is $2/3 h$, and for larger $x$ its slope is at least $5/2$. Adding the inequality for $x=a,a+1,...,a+t-1$ we get
$ F_k (a+t)-F_k (a)>=t+2/3 h t+5/4 t(t-1)=2t^2+t(2/3 h-3/4 t-1/4). $
The last bracket is at least $5/48 h-1/4$ and so positive, since $h>=3$.]

#sec[4. Proof of Theorem 1]

We use induction on $n$. For $n=1$ and $n=2$ the statement is clear. If $n=3^k$, then $F_d (n)=n^2$ by Lemma 2(a), since $bb(F)_3^d$ contains affine subspaces of dimension $k$, and the sets that attain this value are exactly these subspaces. So let $h<n<3h$ with $h=3^(k-1)$ and $k>=2$, and suppose that the theorem holds for all smaller sizes. In particular for $m<n$ the number $F_j (m)$ is the same for all $j$ with $3^j>=m$. We use this as follows.

(\*) A set of $m<n$ points, in a space of any dimension, has $T<=F_j (m)$ for every $j$ with $3^j>=m$.

Let $S$ be a set of $n$ points of $bb(F)_3^d$ with $T(S)=F_d (n)$, $d>=k$, and suppose that its affine span has dimension greater than $k$. We replace $bb(F)_3^d$ by this span. There $S$ still has the largest possible $T$. So $d>k$, no hyperplane contains $S$, and $T(S)>=F_k (n)>=h^2+G(u)$ with $u=n-h$. Let $a=n-t$ be the largest number of points of $S$ in a hyperplane. Then $1<=t<=3/4 h$ by Lemma 4. Choose a hyperplane $E$ with $a$ points of $S$, and let $b>=c$ be the numbers of points of $S$ in the two hyperplanes parallel to $E$. Then $a>=b>=c$ and $b+c=t$.

_First case: $a<h$._ Put $a=h-delta$. Then $u>=2$, since $u=1$ would give $t<=1$ and $a>=h$. From $delta=t-u$ and Lemma 4(c) we get
$ 0<delta/h<=(12r-3r^2)/((1+r)(8-r))-r=(r(4-10r+r^2))/((1+r)(8-r)). $
The factor $4-10r+r^2$ is negative for $1/2<=r<=2$. So $r<1/2$, the numerator is at most $4r-9r^2<=4/9$, the denominator is at least 8, and $delta\/h<=1/18$. All three levels have fewer than $h$ points, so $T$ of a level is at most $F_(k-1)$ of its size by (\*), and we can apply Lemma 3(d). It gives $T(S)<=h^2+G(u)+delta h(-3+9/4+11/36)<h^2+G(u)$, a contradiction.

_Second case: $a>=4/3 h$._ The two smaller levels have $T<=b^2$ and $T<=c^2$. By Lemma 2(c), (\*) and Lemma 6
$ T(S)<=F_k (a)+b^2+c^2+6b c<=F_k (a)+2t^2<F_k (a+t)=F_k (n), $
a contradiction.

_Third case: $a=h+s$ with $0<=s<h\/3$._ Here $u=s+t$. By (\*) and Lemma 5 the largest level has $T<=F_k (h+s)=h^2+G(s)$. The other two levels have $b,c<=t<h$ points. So (\*) and Lemma 2(c) give
$ T(S)<=h^2+G(s)+G(t). $
Suppose first that $s>0$. Let $v$ be the larger and $w$ the smaller of the numbers $s$ and $t$, and let $b'>=c'$ with $b'+c'=v$ give the value $G(v)$. Then $c'+w<=v\/2+w<=3/8 h+1/3 h<h$. If we replace $c'$ by $c'+w$, then $F_(k-1)(c')$ does not decrease and $6b'c'$ grows by $6b'w>=3v w>=3w^2$. So $G(s+t)>=G(v)+3w^2>G(v)+2w^2>=G(s)+G(t)$ and $T(S)<h^2+G(u)$, a contradiction.

Let finally $s=0$. Then $u=t$ and $T(S)<=h^2+G(u)$, so equality holds in all estimates. In particular $T(S inter E)=h^2$, and $S inter E$ is an affine subspace $A$ of dimension $k-1$ by Lemma 2(a). If $t=1$, then $S$ consists of $A$ and one more point and lies in a subspace of dimension $k$, a contradiction. If $t>=2$, then $b,c>=1$, because for $c=0$ the two smaller levels would contribute at most $t^2<3/2 t^2<=G(t)$. Moreover the number of lines that meet all three levels is exactly $b c$. So for every point $p$ of the second level and every point $q$ of the third level the point $-p-q$ lies in $A$. Translate $S$ so that $A$ becomes a linear subspace. Fix $p$ and $q$. Then the third level is contained in $-p+A$ and the second in $-q+A=p+A$. So $S$ lies in the linear subspace spanned by $A$ and $p$, which has dimension $k$. This is the final contradiction. $square$

Lemma 5 also gives a recursion. For $k>=2$ and $0<=u<=3^(k-2)$ an optimal set of $3^(k-1)+u$ points can be built from a full hyperplane and two optimal smaller sets in the parallel hyperplanes. This is not true for all $u$. In dimension 3 a set of 18 points that contains a plane has at most $12+f_2 (5)+f_2 (4)+5 dot 4=35$ lines, but the complement of a set of 9 points without a line has 36.

#sec[5. The deck of 81 cards]

For $n<=27$ the numbers $f(n)=f_3 (n)$ are known [2, 3, 4]. By Theorem 1 they are also the maxima for the usual cards with four properties and for cards with any larger number of properties. For $28<=n<=81$ the maximum is attained in dimension 4. We determined it for all these $n$ with a computer. Here is $f(n)$ for all $n$ up to 81.

#{set text(size:9.3pt)
[#block(breakable:false,above:7pt,below:0pt)[#table(columns:(auto,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr),align:center+horizon,inset:(x:1pt,y:3.4pt),
 [$n$],[*1*],[*2*],[*3*],[*4*],[*5*],[*6*],[*7*],[*8*],[*9*],[*10*],[*11*],[*12*],[*13*],[*14*],[*15*],[*16*],[*17*],[*18*],
 [$f$],[0],[0],[1],[1],[2],[3],[5],[8],[12],[12],[13],[14],[16],[19],[23],[26],[30],[36])]
#block(breakable:false,above:7pt,below:0pt)[#table(columns:(auto,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr),align:center+horizon,inset:(x:1pt,y:3.4pt),
 [$n$],[*19*],[*20*],[*21*],[*22*],[*23*],[*24*],[*25*],[*26*],[*27*],[*28*],[*29*],[*30*],[*31*],[*32*],[*33*],[*34*],[*35*],[*36*],
 [$f$],[41],[47],[54],[62],[71],[81],[92],[104],[117],[117],[118],[119],[121],[124],[128],[131],[135],[140])]
#block(breakable:false,above:7pt,below:0pt)[#table(columns:(auto,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr),align:center+horizon,inset:(x:1pt,y:3.4pt),
 [$n$],[*37*],[*38*],[*39*],[*40*],[*41*],[*42*],[*43*],[*44*],[*45*],[*46*],[*47*],[*48*],[*49*],[*50*],[*51*],[*52*],[*53*],[*54*],
 [$f$],[146],[152],[159],[167],[176],[186],[197],[209],[222],[231],[241],[252],[264],[276],[289],[305],[323],[342])]
#block(breakable:false,above:7pt,below:0pt)[#table(columns:(auto,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr),align:center+horizon,inset:(x:1pt,y:3.4pt),
 [$n$],[*55*],[*56*],[*57*],[*58*],[*59*],[*60*],[*61*],[*62*],[*63*],[*64*],[*65*],[*66*],[*67*],[*68*],[*69*],[*70*],[*71*],[*72*],
 [$f$],[357],[373],[390],[408],[427],[447],[470],[491],[513],[536],[560],[585],[611],[638],[666],[695],[725],[756])]
#block(breakable:false,above:7pt,below:0pt)[#table(columns:(auto,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr),align:center+horizon,inset:(x:1pt,y:3.4pt),
 [$n$],[*73*],[*74*],[*75*],[*76*],[*77*],[*78*],[*79*],[*80*],[*81*],
 [$f$],[788],[821],[855],[890],[926],[963],[1001],[1040],[1080])]]}

The file `data/maxima.txt` contains for every $n$ a set of $n$ cards with $f(n)$ SETs. The upper bounds are obtained as follows. Let $S$ be a set of $n$ points of $bb(F)_3^4$ with $0<n<81$. In the proof of Lemma 2(d) the numbers $|z_ell|^2$ and $"Re" z_ell^3$ for a linear function with levels of sizes $a>=b>=c$ are
$ Q=a^2+b^2+c^2-a b-b c-c a, quad C=1/2 (3(a^3+b^3+c^3+6a b c)-n^3). $
Their sums over all $ell eq.not 0$ are $81n-n^2$ and $81T(S)-n^3$. So for some $ell$ with $Q>0$ we have $81T(S)-n^3<=(81n-n^2)C\/Q$, and for some other one the opposite inequality.

For $28<=n<=47$ the first inequality and Lemma 2(c) together give the bound in the table. One only has to go through all possible sizes of the levels. For $n>=61$ we use the complement. By the identity in the proof of Lemma 2(b) a set of $n=81-m$ points contains exactly $1080-40m+m(m-1)\/2$ lines minus the number of lines in its complement. There are sets of 20 points of $bb(F)_3^4$ without a line [5], so for $m<=20$ the complement can be chosen without lines, and this is best possible. For $48<=n<=60$ the complement $D$ has $m=81-n$ points, and every such set contains at least
$ 3, 4, 5, 6, 7, 8, 9, 15, 21, 26, 29, 32, 36 quad "lines for" quad m=21, 22, ..., 33. $
To prove this we assume that $D$ has fewer lines and apply the opposite inequality to $D$. We also use the smallest numbers of lines in the three levels, which are known from dimension 3, and the fact that for level sizes $x<=y<=z$ every point of the smallest level lies on at least $y+z-27$ lines that meet all levels. Only 30 triples of level sizes remain. For each of them we try all possibilities for the two larger levels, one of them up to affine maps of $bb(F)_3^3$ and the other up to translations. The smallest level is then chosen among the points that lie on few lines with the other two. Three programs that were written independently of each other give the same result.

#sec[6. Verification]

Theorem 1 has been verified in Lean 4 with Mathlib. The file `lean/SetMaximum.lean` contains the definitions, the statement on the span and the equality of the maxima, and it follows the proof given here. The exported proof was also checked by the independent kernel nanoda. As a further test the program `check/lemmas.py` compares all inequalities in Lemmas 3, 5 and 6 with the exact values for $h=3,9,27$. The table in Section 5 is not part of the formal proof. The values $f_3 (n)$ are computed again from all $2^27$ subsets of $bb(F)_3^3$. The program `check/deck.cpp` contains the search for $48<=n<=60$, and `check/deck.py` checks the sets in `data/maxima.txt` and the other upper bounds. All programs are run by `verify_packet.py` in less than a minute.

#sec[References]

#set text(size:9.8pt)
#set par(spacing:0.62em)

[1] S. J. Miller (ed.), Combinatorial and additive number theory problem sessions: '09–'25, #link("https://arxiv.org/abs/1406.3558")[arXiv:1406.3558], Conjecture 2012.1 and Problem 2015.6, both due to N. Kaplan.

[2] L. Luna, V. Ganesh, J. Stevens, Kaplan's conjecture on lines in $#F3 ^n$ for at most 27 points: a machine-verified proof with AIProver, #link("https://arxiv.org/abs/2612.49715")[arXiv:2612.49715] (19 December 2026).

[3] J. Stevens, D. Wilson, R. Kelley, The maximum number of sets for 12 cards is 14, #link("https://arxiv.org/abs/2501.12565")[arXiv:2501.12565] (2025, second version 2026).

[4] J. Stevens, The maximum number of sets for 16 cards is 26, #link("https://arxiv.org/abs/2611.18722")[arXiv:2611.18722] (2026).

[5] G. Pellegrino, Sul massimo ordine delle calotte in $S_(4,3)$, _Matematiche_ 25 (1970), 149–157.

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. The proof was found by a language model and checked line by line by a language model of another family. It has not been reviewed by an outside mathematician.]
