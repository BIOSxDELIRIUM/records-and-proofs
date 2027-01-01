#set document(title: "Covers that cannot exist: a bound for antipodal covers of complete graphs", author: "BIOS × Delirium Research Lab")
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
    A bound for antipodal covers of complete graphs #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10.3pt,lang:"en",fill:ink)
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

#label[COMBINATORICS   /   DISTANCE-REGULAR GRAPHS]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[Covers that cannot exist]
#v(4pt)
#text(size:13pt,fill:dark)[A bound for antipodal covers of complete graphs]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

An antipodal cover of a complete graph consists of $n$ groups of $r$ vertices. There are no edges inside a group, between any two groups the edges form a perfect matching, and two vertices of different groups that are not adjacent have exactly $c$ common neighbours. We prove a simple necessary condition. Let $c>=2$, let the least eigenvalue be an integer $-m<=-4$, and let $a-1$ be the number of common neighbours of two adjacent vertices. Then
$ a^2+(c-1)^2<=2(c-1)(n-1). $
For $c=2$ we prove a stronger bound, with $a^2$ close to $n$ instead of $2n$. Together with a finite version of the second proof this excludes 47 parameter sets with $n<=1300$ that pass all tests in a recent computer scan [5]. The classical theorems on large cliques exclude one of them, $(66,28,2)$, and do not reach the other 46. The smallest of these are $(65,17,3)$ and $(91,40,2)$.

#sec[1. The results]

An _$(n,r,c)$-cover_ is a graph $Gamma$ whose vertex set is the union of $n$ disjoint sets with $r$ vertices, the _fibres_, such that there are no edges inside a fibre, the edges between any two fibres form a perfect matching, and any two vertices of different fibres that are not adjacent have exactly $c$ common neighbours. For $n,r>=2$ and $c>=1$ these are the antipodal distance-regular graphs of diameter 3 [1]. Every vertex has $k=n-1$ neighbours. Put
$ a=n-1-(r-1)c, quad quad b=c-1. $
Two adjacent vertices have $a-1$ common neighbours. Besides $k$ and $-1$ the graph has two eigenvalues $p>0>-m$, the roots of $X^2-(n-2-r c)X-(n-1)$. They are integers unless $n=r c+2$ [1]. We have
$ k=p m, quad quad r c=(m-1)(p+1), quad quad a=p-m+c+1. quad quad (1) $

#theorem[Theorem 1.][Let $Gamma$ be an $(n,r,c)$-cover with $c>=2$ whose least eigenvalue is an integer $-m<=-4$. Then $a^2+b^2<=2b k$.]

#theorem[Theorem 2.][Let $Gamma$ be an $(n,r,2)$-cover whose least eigenvalue is an integer $-m<=-4$, and let $d=a-1>=64$. Then $k>d^2+d+1-4d^(3\/2)$.]

For $c=2$ Theorem 1 says only that $k>=(a^2+1)\/2$. In Section 5 we describe a finite test that replaces Theorem 2 for smaller $d$. The following parameter sets are excluded. All of them have integral eigenvalues and multiplicities and pass the tests in the scan of Plummer and Kovaľ [5]; the scan makes no statement about existence. None of them satisfies the conditions of the theorem of Metsch [4; 8, Result 2.1] that guarantee large cliques. For $c=2$ Brouwer and Neumaier [7] showed that there are large cliques if $2k<d(d+3)$ with $d=a-1$. This holds for none of the sets, but $(66,28,2)$ is the case of equality, $2 dot 65=10 dot 13$. By the remark on equality in [7, p. 59] every graph $Gamma (x)$ would again be a union of complete graphs with 11 vertices, and 11 does not divide 65. So this set was already excluded in 1988, and we keep it as a check of our test. Other recent exclusions of covers use lattices and congruences for ranks [5, 9], and they do not reach the sets below.

#block(breakable:false, inset:(left:4pt))[#set text(size:9.6pt); #set par(justify:false)
_By Theorem 1:_ (65,17,3), (175,50,3), (251,34,6), (325,55,5), (336,34,8), (344,75,4), (353,105,3), (372,81,4), (441,98,4), (531,162,3), (540,78,6), (561,171,3), (568,128,4), (595,50,10), (601,183,3), (640,144,4), (721,55,11), (751,171,4), (833,105,7), (891,162,5), (1015,316,3), (1024,235,4), (1079,338,3), (1128,81,12), (1135,127,8), (1216,136,8), (1275,297,4).

_By the test in Section 5:_ (66,28,2), (91,40,2), (120,54,2), (217,100,2), (244,112,2), (320,150,2), (364,170,2), (375,175,2), (508,240,2), (601,287,2), (603,286,2), (616,294,2), (676,322,2), (721,343,2), (868,416,2), (936,448,2), (1008,486,2), (1084,522,2), (1141,551,2), (1177,570,2).]

If we join any two vertices of the same fibre in a cover with $c=m-1$, we get a strongly regular graph with the parameters of the point graph of a generalized quadrangle of order $(s,t)=(p,m)$, and the fibres form a _spread_, a partition into cliques with $s+1$ vertices. Conversely, every spread of a strongly regular graph with these parameters gives such a cover [1, 3]. So Theorem 1 has the following consequence.

#theorem[Corollary 3.][Let $s$ and $t>=4$ be integers. If a strongly regular graph with parameters $((s+1)(s t+1),s(t+1),s-1,t+1)$ has a spread, then $s^2+(t-2)^2<=2s t(t-2)$.]

For graphs that come from a generalized quadrangle a better bound is known: if $s>t^2-t$, there is no spread [2]. Corollary 3 holds for all graphs with these parameters. For $t=4$ it excludes $s>=16$, and in particular the covers with parameters $(65,17,3)$ and $(81,21,3)$.

The idea of the proof is as follows. If $a$ is large, the graph contains large cliques, which we call lines, such that every edge lies in exactly one line. Then we count the lines in two ways. For the first step we use a count of Spielman in the form of Babai and Wilmes [6, Lemma 3.1], who treat the asymptotic case.

#sec[2. Lines]

#theorem[Lemma 4.][Let $Gamma$ be an $(n,r,c)$-cover with $c>=2$ and $a^2+b^2>2b k$. Then there is a set of cliques, called _lines_, such that every edge lies in exactly one line. Every line has $q+1$ vertices with a number $q<=a$ that satisfies $q(q+1)>k$.]

#proof[If $a<=b$, then $a^2+b^2<=2b^2<=2b k$. So $a>b$. For a vertex $x$ let $Gamma (x)$ be the graph induced on the $k$ neighbours of $x$. Every vertex of $Gamma (x)$ has $a-1$ neighbours in $Gamma (x)$, and two nonadjacent vertices of $Gamma (x)$ lie in different fibres and have at most $b=c-1$ common neighbours in $Gamma (x)$, since $x$ is another one.

Let $x y$ be an edge and let $F$ be the graph induced on the $a-1$ common neighbours of $x$ and $y$. Two nonadjacent vertices of $F$ have at most $b-1$ common neighbours in $F$. For a vertex $z$ of $F$ let $e_z$ be the number of vertices of $F$ that are different from $z$ and not adjacent to $z$. In $Gamma (x)$ the vertex $z$ has $a-1$ neighbours: $y$, the $a-2-e_z$ neighbours in $F$, and $e_z$ vertices outside $F union {y}$. There are $k-a$ vertices in $Gamma (x)$ outside $F union {y}$. They are not adjacent to $y$, so each of them has at most $b$ neighbours in $F$. Hence
$ sum_(z in F) e_z<=b(k-a)<(a-b)^2/2, quad quad (2) $
where the second inequality is our assumption.

If $z$ and $z'$ are nonadjacent vertices of $F$, they have together at most $(a-3)+(b-1)$ neighbours in $F$, and so $e_z+e_(z')>=a-b$. Put $R=a-b$. Then the vertices with $e_z<R\/2$ are pairwise adjacent. Let $C$ be a maximal clique of $F$ that contains them, and $h=|C|$. Every vertex $z in F without C$ has $e_z>=R\/2$, and it has at most $b-1$ neighbours in $C$, because these are common neighbours of $z$ and of a vertex of $C$ that is not adjacent to $z$. We count the nonadjacent pairs from both sides and get
$ sum_(z in F)e_z>=(a-1-h)(R/2+max(0,h-b+1)). $
If $h<=b-1$, the right-hand side is at least $(a-b)R\/2=R^2\/2$. If $h=b-1+u$ with $0<=u<=R\/2$, it is $(R-u)(R\/2+u)=R^2\/2+u(R\/2-u)>=R^2\/2$. Both contradict (2). So $h>b-1+R\/2$.

The set $C union {x,y}$ is a maximal clique of $Gamma$. It has $q+1$ vertices, where $q=h+1>(a+b)\/2$. We call a maximal clique with $q+1$ vertices a line if $q>(a+b)\/2$. So every edge lies in a line. Suppose that $x y$ lies in two lines. They correspond to two maximal cliques $C_1,C_2$ of $F$ with more than $(a+b)\/2-1$ vertices. So $|C_1 inter C_2|>a+b-2-(a-1)=b-1$. But there are nonadjacent vertices $z in C_1 without C_2$ and $z' in C_2 without C_1$, and $C_1 inter C_2$ consists of common neighbours of $z$ and $z'$, a contradiction. So every edge lies in exactly one line. Since a clique of $Gamma (x)$ has at most $a$ vertices, $q<=a$.

It remains to show $q(q+1)>k$. For $b>=2$ we have $b(a+b)^2>=2a^2+2b^2$ and so $k<(a^2+b^2)\/(2b)<=(a+b)^2\/4<q^2$. Let $b=1$. The lines through $x$ divide $Gamma (x)$ into cliques with more than $(a+1)\/2$ vertices. We call them parts. A vertex $z$ of one part has at most one neighbour in another part $P$: otherwise $z$ would be adjacent to all vertices of $P$, because nonadjacent vertices have at most one common neighbour in $Gamma (x)$, and $P union {x}$ would not be a maximal clique. If there were two edges $z w$ and $z' w'$ between two parts, then $z$ and $w'$ would be nonadjacent with the common neighbours $z'$ and $w$. So there is at most one edge between two parts. The number of parts is less than $2k\/(a+1)<(a^2+1)\/(a+1)<=a$. A part with $q<a$ vertices sends $q(a-q)>=a-1$ edges to the other parts, which is impossible. So $q=a$ for all lines, and $a(a+1)>(a^2+1)\/2>k$.]

#sec[3. Counting lines]

#theorem[Lemma 5.][Let $Gamma$ be an $(n,r,c)$-cover whose least eigenvalue is an integer $-m$. Suppose that there are lines such that every edge lies in exactly one line, and that every line has $q+1$ vertices with a number $q<=a$ that satisfies $q(q+1)>k$. Then $c>=m-1$ and $p c<=m(m-1)^2$.]

#proof[Let $A$ be the adjacency matrix and $E$ the orthogonal projection to the eigenspace for $-m$. Since $Gamma$ is distance-regular, $E$ has a constant diagonal entry $g$ and a constant entry $g'$ for adjacent pairs, and $A E=-m E$ gives $k g'=-m g$. The dimension of the eigenspace is $n(r-1)p\/(p+m)$ [1], so $g=(r-1)p\/(r(p+m))$. For a line $L$ with $q+1$ vertices the sum of the entries of $E$ over $L times L$ is not negative. So $(q+1)(g+q g')>=0$ and $q<=k\/m=p$.

Let $r_x$ be the number of lines through the vertex $x$. The numbers $q$ of these lines have the sum $k=p m$. So $r_x>=m$, with equality only if all lines through $x$ have $p+1$ vertices. Let $w$ be the number of vertices with $r_x=m$. For the incidence matrix $N$ of vertices and lines we have
$ N N^T=(A+m I)+D, $
where $D$ is the diagonal matrix with the entries $r_x-m$. Both summands are positive semidefinite. So the kernel of $N N^T$ consists of vectors in the eigenspace for $-m$ that vanish at all vertices with $r_x>m$. The orthogonal projection $Pi$ to this kernel has diagonal entries at most $g$, because $E-Pi$ is positive semidefinite, and the entry 0 at the vertices with $r_x>m$. So the kernel has dimension at most $w g$, and there are at least $op("rank") N>=n r-w g$ lines.

On the other hand, the number of lines is the sum of $1\/(q+1)$ over all pairs of a vertex and a line through it. At a vertex with $r_x=m$ the sum is $m\/(p+1)$. At the other vertices it is less than 1, because $1\/(q+1)=q\/(q(q+1))<q\/k$ and the numbers $q$ have the sum $k$. If $w=0$, there are less than $n r$ lines, a contradiction. So $w>0$. Then there are lines with $q=p$, and hence $p<=a$. By (1) this means $c>=m-1$. Moreover $n r-w g<=n r-w+w m\/(p+1)$, and so $1-g<=m\/(p+1)$. With $r=(m-1)(p+1)\/c$ we compute
$ 1-g-m/(p+1)=(p c-m(m-1)^2)/((m-1)(p+m)(p+1)), $
and the second claim follows.]

_Proof of Theorem 1._ Suppose that $a^2+b^2>2b k$. Then $a>b$, as we have seen, and by Lemmas 4 and 5 we have $c>=m-1$ and $p<=m(m-1)^2\/c<=m(m-1)$. With (1) we write the assumption as
$ phi(b)=(p-m+2+b)^2+b^2-2m p b>0. $
Since $r>=2$, we have $2c<=(m-1)(p+1)$, and so $2b<=(m-1)p+m-3$. In this range $phi'(b)=4b+2(p-m+2)-2m p$ is negative. Because $b>=m-2$, it follows that $phi(m-2)>=phi(b)>0$, that is, $p^2+(m-2)^2>2m(m-2)p$. Here $p>m-2$ because $a>b$. So
$ 2m(m-2)<p+(m-2)^2/p<m(m-1)+m-2=m^2-2. $
This means $m^2-4m+2<0$, which is false for $m>=4$. #h(1fr) $square$

_Proof of Corollary 3._ Deleting the edges inside the cliques of the spread gives an $(s t+1,s+1,t-1)$-cover with $p=s$, $m=t$ and $a=s$ [1, 3]. Theorem 1 with $b=t-2$ and $k=s t$ is the claim. #h(1fr) $square$

#sec[4. Two common neighbours]

Let $c=2$. Then every graph $H=Gamma (x)$ has $k$ vertices, every vertex has $d=a-1$ neighbours in $H$, and two nonadjacent vertices of $H$ have at most one common neighbour in $H$. In this section $H$ is any graph with these properties. We look for conditions under which every component of $H$ is a complete graph with $d+1$ vertices. If this is true for all $x$, then every edge of $Gamma$ lies in exactly one maximal clique, and it has $a+1$ vertices. If moreover $a(a+1)>k$, then Lemma 5 gives $2=c>=m-1$, which is impossible for $m>=4$.

Let $K$ be a component of $H$ that is not complete. Common neighbours of two adjacent vertices $x,y$ of $H$ are adjacent, since otherwise they would have the common neighbours $x$ and $y$. So every edge of $H$ lies in a unique maximal clique. For a vertex $x$ of $K$ let $P_x$ be the list of the numbers $|Q|-1$ for the maximal cliques $Q$ that contain $x$. It is a partition of $d$, and its parts are less than $d$, because $K$ is not complete. Put $U_x=sum_(h in P_x)h^2$. A neighbour $y$ of $x$ in a clique with $|Q|=h+1$ has $d-h$ neighbours that are not adjacent to $x$ and different from $x$. All these vertices, for all $y$, are different, since they have only one common neighbour with $x$. So $sum_(h in P_x) h(d-h)<=k-1-d$, that is,
$ U_x>=S, quad quad S=d^2+d+1-k. quad quad (3) $

Let $Q$ be a maximal clique of $K$ with $h+1$ vertices. Let $Y$ be the set of all vertices outside $Q$ that have a neighbour in $Q$, and $Z$ the set of the remaining vertices of $K$. A vertex $y in Y$ has only one neighbour in $Q$. So $|Y|=(h+1)(d-h)$ and $|Z|<=k-(h+1)(d+1-h)$. Two adjacent vertices of $Y$ have the same neighbour in $Q$: if $y,y'$ had different neighbours $x,x'$, then $y$ and $x'$ would be nonadjacent with the common neighbours $x$ and $y'$. For an edge $x y$ let $u_(x y)$ be $|Q'|-1$ for the maximal clique $Q'$ that contains it. Now let $x in Q$ and $y in Y$ be adjacent. Every maximal clique $Q'$ through $y$ that does not contain $x$ has all its other vertices in $Z$. Let $y$ give $|Q'|-1$ points to each of these $|Q'|-1$ vertices. Altogether $y$ gives $U_y-u_(x y)^2$ points. A vertex $z in Z$ receives points from at most one vertex of every maximal clique through $z$, since two vertices $y,y'$ of such a clique would be adjacent, would have the same neighbour $x in Q$, and would be two common neighbours of $x$ and $z$. So $z$ receives at most $d$ points, and
$ sum_(x in Q)sum_(y in Y, y tilde x)(U_y-u_(x y)^2)<=d(k-(h+1)(d+1-h)). quad quad (4) $

Let $w_1,...,w_(d-1)>=0$ be any numbers. For a partition $P$ and $h in P$ put $W_P=sum_(j in P)w_j$, $U_P=sum_(j in P)j^2$,
$ A_P (h)=W_P-w_h, quad B_P (h)=U_P-h^2, quad C(P)=d sum_(h in P)w_h/(h+1)(k-(h+1)(d+1-h)). $
We multiply (4) by $w_h$ and add over all $Q$. With $u=u_(x y)$ and the partitions $P=P_x$, $P'=P_y$ this gives
$ sum_(x y)(A_P (u)B_(P')(u)+A_(P')(u)B_P (u))<=sum_x C(P_x), quad quad (5) $
where the first sum is over all edges of $K$.

#theorem[Lemma 6.][Suppose that there are numbers $w_h>=0$ and $f(P,h)$ for all partitions $P$ of $d$ with parts less than $d$ and $U_P>=S$ and for all $h in P$, such that

(a) $f(P,h)+f(P',h)<=A_P (h)B_(P')(h)+A_(P')(h)B_P (h)$ for all $P,P'$ that contain the part $h$, and

(b) $sum_(h in P)h f(P,h)>C(P)$ for all $P$.

Then every component of $H$ is a complete graph with $d+1$ vertices.]

#proof[A vertex $x$ of $K$ lies on $h$ edges with $u_(x y)=h$ for every part $h$ of $P_x$. So (a) and (5) give $sum_x sum_(h in P_x)h f(P_x,h)<=sum_x C(P_x)$, which contradicts (b).]

_Proof of Theorem 2._ Let $d>=64$ and suppose that $k<=d^2+d+1-s$ with $s=4d^(3\/2)$. Put $T=s\/2$ and $w_h=min(h^2,s)$. We have $s<=d^2\/2$, $k<d^2$ and $T^2=4d^3$. By (3) $U_P>=s$ for all $P$, and then also $W_P>=s$. Since $w_h<=h^2$,
$ C(P)<=d k sum_(h in P)h=d^2 k<d T^2\/4. quad quad (6) $
We call a part $h$ _large_ if $h^2>T$. For a part $h$ that is not large we put $f(P,h)=(s-h^2)B_P (h)$. For a large part $h$ with $(d-h)^2<=T$ we put $f(P,h)=0$. For a large part $h$ with $(d-h)^2>T$ we put $f(P,h)=T^2\/2$ if $P$ has at least two large parts, and $f(P,h)=-T^2\/2$ otherwise.

_Condition (a)._ If $h$ is not large, then $A_(P')(h)>=s-h^2$, and (a) is clear. For large $h$ the right-hand side of (a) is not negative. So only the case is left that $(d-h)^2>T$ and that both $P$ and $P'$ have at least two large parts. Then $A$ and $B$ are at least $T$ for both, and the right-hand side is at least $2T^2$.

_Condition (b)._ If $h$ is not large, then $s-h^2>=T$ and $B_P (h)>=s-T=T$, so $f(P,h)>=T^2$. If $P$ has no large part or at least two, then all $f(P,h)>=T^2\/2$, and the sum in (b) is at least $d T^2\/2$. Now let $h$ be the only large part and $t=d-h>=1$. For the other parts $j$ we have $B_P (j)>=h^2$. If $t^2>T$, then the sum is at least
$ t T h^2-h T^2/2. $
Since $h t>T$ and $h^2>T$, we have $t T h^2>max(h,t)T^2$, so the sum is greater than $max(h,t)T^2\/2>=d T^2\/4$. If $t^2<=T$, then the sum is at least $t(s-t^2)h^2$, and $C(P)<=d k(s\/h+t)$. So it is enough to show
$ F(t)=(t(s-t^2)(d-t)^3)/(s+t d)>d k quad "for" 1<=t<=sqrt(T). $
The function $log F$ is concave, since $(log(t\/(s+t d)))''=-1\/t^2+d^2\/(s+t d)^2<0$. So it is enough to check the two ends. For $t=sqrt(T)$ we have $s=2t^2$ and $2t<=d$, hence $s<=t d$ and
$ F(t)>=(t dot t^2 dot (d\/2)^3)/(2t d)=(s d^2)/32=d^(7\/2)/8>=d^3>d k. $
For $t=1$ we have to show $(1-1\/s)(1-1\/d)^3>(k\/d^2)(1+d\/s)$. The left-hand side is at least $1-4\/d$. Since $k\/d^2<=1+2\/d-4\/sqrt(d)$ and $d\/s=1\/(4sqrt(d))$, the right-hand side is at most $1+2\/d-15\/(4sqrt(d))$. This is smaller, because $15sqrt(d)>24$. So (b) holds in all cases.

By Lemma 6, for every $x$ the graph $Gamma (x)$ is a disjoint union of complete graphs with $a=d+1$ vertices. As $k<d^2<a(a+1)$, Lemma 5 gives $m<=3$, a contradiction. #h(1fr) $square$

#sec[5. A finite test]

For small $d$ we look for the numbers in Lemma 6 by computer. Let $S>=d$ and $w_h=min(h^2,S)$. Then $W_P>=S$ for all $P$ in question, and $A_P (h)$ and $B_P (h)$ are at least $l_h=max(d-h,S-h^2)$. The numbers
$ f_0 (P,h)=l_h (A_P (h)+B_P (h)-l_h) $
satisfy (a), since the difference of the two sides is $(A_P-l_h)(B_(P')-l_h)+(A_(P')-l_h)(B_P-l_h)$. If they also satisfy (b), we are done. Otherwise we enlarge $f_0 (P,h)$ by a constant for the few partitions $P$ for which (b) fails, and for the other partitions we reduce the numbers as far as (a) requires it. Then we check (a) and (b) again in exact rational arithmetic.

For $(66,28,2)$ we have $k=65$, $d=10$ and $S=46$. There are nine partitions of 10 with parts less than 10 and $U_P>=46$, and $f_0$ satisfies (b) for all of them. So every graph $Gamma (x)$ would be a disjoint union of complete graphs with 11 vertices, which is impossible because 11 does not divide 65, in agreement with [7]. For $(91,40,2)$ there are 21 partitions, and $f_0$ works as well. For $(120,54,2)$ there are 44, and two of them, $(6,6)$ and $(7,5)$, have to be treated separately. The largest case in the list is $(1177,570,2)$ with $d=37$ and 10768 partitions. In all 20 cases $a(a+1)>k$ and $m>=4$, so there is no cover.

#sec[6. Verification]

The program `check/covers.py` checks for all 47 parameter sets that the eigenvalues and multiplicities are integers, that the conditions of Metsch [4, 8] and the strict inequality of Brouwer and Neumaier [7] fail, with equality in the latter only for $(66,28,2)$, and that Theorem 1 or the test in Section 5 excludes them. As a control it applies both to a sample of 26 parameter sets of known covers. None of them is excluded. The program `check/example.py` constructs a $(17,5,3)$-cover from a generalized quadrangle of order $(4,4)$ and one of its spreads and checks the identities of Section 3 there. The proofs were found by a language model and checked step by step by a model of another family.

#sec[References]

#set text(size:9.8pt)
#set par(spacing:0.62em)

[1] C. D. Godsil, A. D. Hensel, Distance regular covers of the complete graph, Journal of Combinatorial Theory, Series B 56 (1992), 205–238.

[2] S. E. Payne, J. A. Thas, Finite generalized quadrangles, Pitman, 1984, Section 1.8.

[3] W. H. Haemers, V. D. Tonchev, Spreads in strongly regular graphs, Designs, Codes and Cryptography 8 (1996), 145–157.

[4] K. Metsch, Improvement of Bruck's completion theorem, Designs, Codes and Cryptography 1 (1991), 99–116.

[5] D. Plummer, A. Kovaľ, Distance-regular graphs and Q-polynomial schemes excluded by the 2-adic frame test, 2026, #link("https://doi.org/10.5281/zenodo.25394238")[doi:10.5281/zenodo.25394238].

[6] L. Babai, J. Wilmes, Asymptotic Delsarte cliques in distance-regular graphs, Journal of Algebraic Combinatorics 43 (2016), 771–782, #link("https://arxiv.org/abs/1503.02746")[arXiv:1503.02746].

[7] A. E. Brouwer, A. Neumaier, A remark on partial linear spaces of girth 5 with an application to strongly regular graphs, Combinatorica 8 (1988), 57–61.

[8] K. Metsch, On a characterization of bilinear forms graphs, European Journal of Combinatorics 20 (1999), 293–306.

[9] M. J. Dakessian, Nonexistence of the distance-regular antipodal (25,3,7)-cover and of an infinite family containing it, 2026, #link("https://doi.org/10.5281/zenodo.24542162")[doi:10.5281/zenodo.24542162].

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. It has not been reviewed by an outside mathematician.]
