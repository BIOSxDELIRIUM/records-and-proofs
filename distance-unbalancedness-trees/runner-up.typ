#set document(title: "The runner-up to the star: a conjecture on distance-unbalancedness of trees", author: "BIOS × Delirium Research Lab")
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
    Distance-unbalancedness of trees #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10.5pt,lang:"en",fill:ink)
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

#label[COMBINATORICS   /   GRAPH THEORY]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[The runner-up to the star]
#v(4pt)
#text(size:13pt,fill:dark)[A conjecture on distance-unbalancedness of trees]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

Two vertices of a tree compete for votes: every vertex votes for the closer one, and a vertex at equal distance abstains. Add up the absolute differences between the two results over all pairs of vertices. The star has the smallest total among all trees with $n>=5$ vertices, as Kramer and Rautenbach proved in 2021 [2]. Miklavič and Šparl conjectured that the second smallest total belongs to exactly one tree, which consists of two equal stars [1]. We prove this for all $n>=5$. In particular, every other tree with $n$ vertices has a total of at least $3/2 (n-2)^2$, while the star has $(n-1)(n-2)$.

#sec[1. The result]

For two different vertices $x,y$ of a connected graph $G$ let $n_(x y)$ be the number of vertices that are closer to $x$ than to $y$. The _distance-unbalancedness_ of $G$ is
$ U(G)=sum_({x,y})|n_(x y)-n_(y x)|, $
where the sum is over all pairs of different vertices. For $j>=1$ let $U_j (G)$ be the part of the sum that belongs to the pairs at distance at most $j$.

Write $n=2b+2+e$ with $e in {0,1}$. Let $T_n$ be the tree that consists of two stars with $b$ leaves each, whose centres are joined by an edge if $n$ is even and by a path of length two if $n$ is odd.

#theorem[Theorem 1.][Let $T$ be a tree with $n>=5$ vertices that is not a star. Then
$ U(T)>=(n-1)(n-2)+2b(b-1+e)=ceil(3/2 (n-2)^2), $
and equality holds only for $T=T_n$.]

For a star only the pairs that consist of the centre and a leaf contribute, and $U=(n-1)(n-2)$. So $T_n$ is the only tree with the second smallest distance-unbalancedness. This is Conjecture 4.3 of [1], where the trees with at most 15 vertices were examined by computer. The proof shows a little more: $U_3$ already satisfies the inequality, and the pairs at distance at most four are enough to single out $T_n$.

#sec[2. Proof]

Let $T$ be a tree with $n>=5$ vertices that is not a star. We choose as root a centroid $c$, a vertex such that every component of $T-c$ has at most $n\/2$ vertices. For a vertex $v eq.not c$ let $p(v)$ be its parent, $s_v$ the number of vertices in the subtree that consists of $v$ and everything below $v$, and $k_v$ the number of children of $v$. So $s_v<=n\/2$. For every vertex $v$ let $D_v$ be the sum of $|s_w-s_(w')|$ over all pairs of children $w,w'$ of $v$. The children of $c$ are called _top vertices_. Let $q$ be their number. We have $q>=2$, because a single component of $T-c$ would have $n-1>n\/2$ vertices.

_Pairs at distance one, two and three._ Let $x,y$ have odd distance, and let $f$ be the middle edge of the path between them. A vertex is closer to $x$ if it lies in the component of $T-f$ that contains $x$. If the distance is even and $m$ is the middle vertex, then a vertex is closer to $x$ if it lies in the component of $T-m$ that contains $x$. Hence the pairs at distance 1, 2 and 3 contribute
$ E_1&=sum_(v eq.not c)(n-2s_v), quad quad E_2=sum_v D_v+sum_(v eq.not c)(k_v (n-s_v)-(s_v-1)),\
E_3&=sum_(v eq.not c)(deg p(v)-1)k_v (n-2s_v). $
In $E_2$ the first sum belongs to pairs with two children of the middle vertex $v$, the second to pairs with a child and the parent side of $v$, which has $n-s_v$ vertices. In $E_3$ the middle edge joins $v$ and $p(v)$.

_An identity._ Put $L=(n-1)(n-2)$ and $h=n-2=2b+e$. Let $1+a_1,...,1+a_q$ be the numbers $s_v$ of the top vertices, and
$ A=sum_i a_i=n-1-q, quad quad F=D_c+sum_i a_i (2h-2-3a_i). $
We have $0<=a_i<=b$, and $A>0$ because $T$ is not a star. Then
$ U_3 (T)-L=F+(q-2)sum_(v "top")k_v (n-2s_v)+R, quad quad (1) $
$ R=sum_(v eq.not c)D_v+sum_(v "not top", v eq.not c)(3(s_v-1)(s_(p(v))-s_v-1)+(k_(p(v))-1)k_v (n-2s_v)). $
To see this, note that $E_1-L=-2sum_(v eq.not c)(s_v-1)$. In $E_3$ the factor $deg p(v)-1$ is $1+(q-2)$ for top vertices and $1+(k_(p(v))-1)$ for the others. Apart from the terms with $q-2$, with $k_(p(v))-1$ and with $D_v$, the sum $E_1-L+E_2+E_3$ is
$ sum_(v eq.not c)(k_v (2n-3s_v)-3(s_v-1)). $
Here we insert $k_v=(s_v-1)-sum_w (s_w-1)$, where $w$ runs through the children of $v$. A top vertex with $s_v=1+a_i$ then contributes $a_i (2n-3s_v-3)=a_i (2h-2-3a_i)$, and every other vertex $v eq.not c$ contributes $(s_v-1)(3s_(p(v))-3s_v-3)$. This is (1). All terms of $R$ are nonnegative.

#theorem[Lemma 2.][Let $H=2b(b-1+e)$. If $A<b$, then $F+(b-A)(q-2)>H$. If $A>=b$, then $F>=H$, with equality only in the following cases: $e=0$ and one of the $a_i$ is $b$ and the others are 0, or $e=0$ and the $a_i$ are $b,b-1$, or $e=1$ and the $a_i$ are $b,b$.]

#proof[Put $S=sum_i a_i (b-a_i)>=0$. Since $|a_i-a_j|<=b$, we have $D_c>=1/b sum_(i<j)(a_i-a_j)^2=1/b (q sum_i a_i^2-A^2)$. With $sum_i a_i^2=b A-S$ and $q=2b+1+e-A$ we get
$ F>=f(A)+(3-q/b)S, quad quad f(A)=A(3b-1+3e-(1+1/b)A). $
Here $q<=2b+e<=3b$.

Let $A<b$ and $delta=b-A$. Then $q-2=b-1+e+delta$ and $f(A)+delta(q-2)-H=e b+delta(2-2e-delta\/b)$. This is positive, because $0<delta<b$.

Let $A>=b$ and $e=1$. Then $A<=2b$ since $q>=2$. The function $f$ is concave with $f(b)=H+b$ and $f(2b)=H$. So $F>=H$, and equality requires $A=2b$, hence $q=2$ and $a_1=a_2=b$. In this case $F=2b(4b-3b)=H$.

Let $A>=b$ and $e=0$. Then $b>=2$ and $A<=2b-1$. If $A=b$, then $f(b)=H$, $q=b+1$ and $3-q\/b=2-1\/b>0$. So $F>=H$, and equality requires $S=0$, that is, one $a_i$ is $b$ and the others are 0. If $A=2b-1$, then $q=2$, the $a_i$ are $b$ and $b-1$, and $F=1+b(b-2)+(b-1)(b+1)=H$. In the first case $F=b^2+b(b-2)=H$ as well. Finally let $b<A<2b-1$ and $x=A-b$. Among all choices of numbers $0<=a_i<=b$ with sum $A$, the sum of squares is largest for $b,x,0,...,0$: if two of the numbers lie strictly between 0 and $b$, it grows when we move one unit from the smaller to the larger one. So $S>=x(b-x)$. Moreover $q<=b$ and $f(A)-H=x((1+1\/b)(b-x)-4)$. Hence $F-H>=x((3+1\/b)(b-x)-4)>0$, because $b-x>=2$.]

_The end of the proof._ If $A<b$, then some top vertex $v$ has a child. For it $k_v>=1$ and $n-2s_v=h-2a_i>=2(b-A)$. So (1) and Lemma 2 give $U_3 (T)>L+H$. If $A>=b$, then $U_3 (T)-L>=F>=H$ by (1) and Lemma 2. This proves the inequality. The second expression in Theorem 1 follows from $2b=n-2-e$.

Suppose now that $U(T)=L+H$. Then $U_3 (T)=L+H$, $A>=b$, $F=H$ and $R=0$. By the first product in $R$, every vertex that is neither $c$ nor a top vertex and that has children is the only child of its parent. So below a top vertex the tree is a path, possibly of length 0, whose last vertex may have several leaves as children. We call a rooted tree of this kind a _broom_. In the equality cases of Lemma 2, $T$ consists of two brooms with $b+1$ vertices each, whose roots are joined by an edge if $e=0$ and by a path of length two with middle vertex $c$ if $e=1$. In fact, for $e=0$ one of the top vertices is the root of a broom with $b+1$ vertices, and the rest of the tree is $c$ with $b$ leaves or $c$ with one broom of $b$ vertices below it, which is again a broom with root $c$.

If both brooms are stars with their centres as roots, then $T=T_n$. Otherwise some broom has a root $r$ with a single child, and $r$ has a grandchild $x$. Let $r'$ be the other root. For $e=0$ let $y$ be a child of $r'$, and for $e=1$ let $y=r'$. Then $x$ and $y$ have distance 4, and $r$ is the middle vertex. The component of $T-r$ that contains $x$ has $b$ vertices, and the component that contains $y$ has $n-1-b=b+1+e$. So this pair contributes $1+e>0$ to $U$, and $U(T)>U_3 (T)=L+H$, a contradiction.

It remains to compute $U(T_n)$. The tree $T_n$ satisfies $F=H$ and $R=0$, and the middle sum in (1) vanishes, since $q=2$ or the only top vertex with children has $s_v=n\/2$. So $U_3 (T_n)=L+H$. Pairs at distance four exist only for $e=1$. Their middle vertex is $c$, both components have $b+1$ vertices, and the contribution is 0. There are no pairs at larger distance. Hence $U(T_n)=L+H$. #h(1fr) $square$

#sec[3. Verification]

The program `check/trees.py` generates all trees with 5 to 16 vertices and computes $U$ from the definition. The second smallest values are 14, 24, 38, 54, 74, 96, 122, 150, 182, 216, 254, 294, and each belongs only to $T_n$. The first eleven values agree with the table in [1]. For every tree the program also checks identity (1) and Lemma 2. The proof was found by a language model and checked step by step by a model of another family.

#sec[References]

#set text(size:9.8pt)
#set par(spacing:0.62em)

[1] Š. Miklavič, P. Šparl, Distance-unbalancedness of graphs, Applied Mathematics and Computation 405 (2021), 126233, #link("https://arxiv.org/abs/2011.01635")[arXiv:2011.01635].

[2] M. Kramer, D. Rautenbach, Minimum distance-unbalancedness of trees, Journal of Mathematical Chemistry 59 (2021), 942–950, #link("https://arxiv.org/abs/2012.12786")[arXiv:2012.12786].

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. It has not been reviewed by an outside mathematician.]
