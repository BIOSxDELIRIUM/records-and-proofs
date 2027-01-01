#set document(title: "Two conjectures on partial Moore graphs of degree 57 are false", author: "BIOS × Delirium Research Lab")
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
    Partial Moore graphs of degree 57 #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10.9pt,lang:"en",fill:ink)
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

#label[GRAPH THEORY   /   EXTREMAL COMBINATORICS]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[Two conjectures on partial\
Moore graphs of degree 57 are false]
#v(7pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

It is not known whether a Moore graph of degree 57 and diameter 2 exists. Smith and Montemanni [3] conjectured that the part of such a graph that belongs to 21 or more neighbours of a root cannot be built without cycles of length 3 or 4, and noted that this would settle the question in the negative. We show that the plane over the field with 29 elements gives such a part for 30 of the 57 neighbours. Their second conjecture, which concerns a cyclic construction, fails for 22 neighbours. Both counterexamples are verified in Lean 4. Another construction, also verified in Lean, shows for degree 56 that one can go beyond the bound that holds for bipartite graphs of this kind. For 23 neighbours we give an example that also satisfies the eigenvalue bounds valid in a Moore graph. Finally we describe graphs of girth 5 on 3250 vertices with many more edges than the best ones reported in [1, 3]. None of our examples for degree 57 is contained in a Moore graph, and the existence question remains open. But the computational evidence against the Moore graph is weaker than it seemed.

#sec[1. The conjectures]

A Moore graph of degree $k$ and diameter 2 is a $k$-regular graph of girth 5 with $k^2+1$ vertices. By a theorem of Hoffman and Singleton [5] the degree is 2, 3, 7 or 57, and only for 57 the existence is open. Fix a root of such a graph. We call its $k$ neighbours _branches_ and the $k-1$ further neighbours of a branch its _leaves_. The subgraph formed by $t$ branches and their leaves has the following properties.

+ Every branch has degree $k-1$ and is joined to its own leaves only.
+ Every leaf has degree $t$. It is joined to its branch and to exactly one leaf of each of the other $t-1$ branches.
+ The girth is 5.

The last property needs $t>=3$, which we assume from now on. Following Smith and Montemanni [2, 3] we call any graph with these properties a _potential $t$-subgraph_ for degree $k$, whether or not a Moore graph exists. (In [3] the degree of a branch is given as $k$. This counts the root, which does not belong to the subgraph. We use the definition of [2].) For $k=57$ they found potential $t$-subgraphs for all $t<=20$ with a constraint solver, and they formulated two conjectures in [3]. Conjecture 1 says that the cyclic construction, which is explained in Section 3, gives no potential $t$-subgraph for $k=57$ and $t>=21$. Conjecture 2 says that there is no potential $t$-subgraph at all for $k=57$ and $t>=21$.

#sec[2. Thirty branches]

#theorem[Theorem 1.][Let $q$ be a prime power. There is a potential $(q+1)$-subgraph for degree $2q-1$. In particular, for $k=57$ there is a potential 30-subgraph, and by deleting branches together with their leaves one gets potential $t$-subgraphs for all $t$ with $3<=t<=30$. So Conjecture 2 is false.]

#proof[Let $V$ be a vector space of dimension 2 over the field with $q$ elements. The leaves are the non-zero vectors $v in V$ and the non-zero linear functionals $f$ on $V$. We join $v$ and $f$ if $f(v)=1$. The branches are the $q+1$ one-dimensional subspaces $D$. We join $D$ to the $q-1$ non-zero vectors in $D$ and to the $q-1$ non-zero functionals that vanish on $D$. These are $2(q-1)=k-1$ leaves.

Let $v in D$ be a vector. A functional $f$ with $f(v)=1$ does not vanish on $D$, and for every $D' eq.not D$ exactly one functional that vanishes on $D'$ has the value 1 at $v$. Let $f$ be a functional that vanishes on $D$. Then $f(v)=1$ is impossible for $v in D$, and for every $D' eq.not D$ there is exactly one $v in D'$ with $f(v)=1$. So every leaf has one neighbour among the leaves of every other branch and none in its own.

It remains to look at the girth. There are no triangles among the leaves, since vectors are joined only to functionals. Suppose that $v eq.not v'$ are both joined to $f eq.not f'$. If $v$ and $v'$ are linearly independent, then $f$ and $f'$ agree on a basis and are equal. If $v'=c v$, then $1=f(v')=c$, and $v'=v$. So there is no 4-cycle among the leaves. A cycle of length 3 or 4 through a branch would contain two leaves of this branch that are adjacent or have a common neighbour among the leaves, which was excluded above. Finally, start at a leaf $a$ of a branch $D$, go to its neighbour in a second branch, from there to the neighbour in a third branch and from there to the neighbour $a'$ in $D$. Since there are no triangles, $a' eq.not a$, and together with $D$ we get a 5-cycle. The same argument works for any three branches, so the girth stays 5 when branches are deleted and at least three remain.]

For $q=2$ the graph becomes the Petersen graph when the root is added. The leaves with their adjacency form a well known object of finite geometry, an elliptic semiplane [6]: take the projective plane of order $q$ and remove a point, a line not through this point, all lines through the point and all points of the line. The remaining points and lines fall into $q+1$ classes each, and a class of points together with the matching class of lines is a branch. The scalar maps $v |-> c v$, $f |-> c^(-1) f$ and the map $v |-> det(v, dot)$, $det(v, dot) |-> -v$ preserve the graph and every branch. Together they form a group of order $2(q-1)$ that acts regularly on the leaves of each branch. For $q=29$ this is the dicyclic group of order 56. By [4] a whole Moore graph cannot have such a group, whatever group of order 56 one takes.

Thirty is the limit for graphs of this kind.

#theorem[Proposition 2.][Let $t>=3$. If the leaves of a potential $t$-subgraph for degree $k$ can be divided into two parts such that every edge between leaves joins the two parts, then $t<=(k+3)\/2$.]

#proof[Let $R$ and $S$ be the two parts. Suppose that all leaves of a branch $i$ lie in $R$. Every leaf of another branch has a neighbour in branch $i$ and so lies in $S$. But leaves of two other branches are joined to each other, a contradiction. So every branch has leaves in $R$ and in $S$. Take a leaf $u in R$ of branch $i$. It has $t-1$ neighbours among the leaves, one in every other branch, and each of these has $t-2$ further neighbours in branches other than $i$. These $(t-1)(t-2)$ leaves are different, because there are no 4-cycles, and they lie in $R$. So $R$ contains at least $(t-1)(t-2)$ leaves outside branch $i$, and the same holds for $S$. Hence $2(t-1)(t-2)<=(t-1)(k-1)$.]

By Theorem 2 of [2] a potential $t$-subgraph gives a decreasing set of mutually orthogonal Latin rectangles with $t-1,t-2,dots,1$ rows and $k-1$ columns. So for 56 columns we get 29 rectangles. In [2] there are 19 that were obtained in this way, and a set of 32 due to Wanless is mentioned that does not come from a potential subgraph.

The bound of Proposition 2 is not a bound for all potential subgraphs. The following construction uses a part of the affine plane. It removes some classes of lines and joins points instead, an idea that was used recently by Nagy [11] in an asymptotic setting.

#theorem[Theorem 3.][Let $q$ be an odd prime power and $bb(F)_q$ the field with $q$ elements. Let $U$ be a set of non-zero elements of $bb(F)_q$ such that $2u in U$ for all $u in U$, and such that $1\/u_1+1\/u_2=1\/u_3+1\/u_4$ with $u_1,dots,u_4 in U$ holds only if ${u_1,u_2}={u_3,u_4}$. Then there is a potential $q$-subgraph for degree $2q-1-|U|$. If $q=2^m-1$ is a Mersenne prime, $U={1,2,4,dots,2^(m-1)}$ has both properties. In particular, there is a potential 31-subgraph for degree 56, where Proposition 2 allows only 29 branches.]

#proof[The branches are the elements $s in bb(F)_q$. The leaves of $s$ are the pairs $(s,beta)$ with $beta eq.not 0$, called points, and the pairs $(s,alpha)'$ with $alpha eq.not 0$ and $alpha in.not U$, called lines. These are $2(q-1)-|U|$ leaves. We join $(s,beta)$ to $(s',alpha)'$ if $alpha beta (s-s')=1$, and $(s,beta)$ to $(s',-beta)$ if $s-s'=1\/(u beta)$ for some $u in U$. The second relation is symmetric. Let $s' eq.not s$ and $alpha=1\/(beta(s-s'))$. If $alpha in.not U$, the only neighbour of $(s,beta)$ in branch $s'$ is the line $(s',alpha)'$. If $alpha in U$, it is the point $(s',-beta)$. A line $(s',alpha)'$ has the only neighbour $(s,1\/(alpha(s-s')))$ in branch $s$. So every leaf has one neighbour in every other branch and none in its own.

Two points $(s_1,beta_1) eq.not (s_2,beta_2)$ have at most one common line, because $beta_1(s_1-s')=beta_2(s_2-s')=1\/alpha$ determines $s'$ if $beta_1 eq.not beta_2$ and is impossible if $beta_1=beta_2$. Lines are not joined to lines, and points only to points with the opposite $beta$. So a triangle would consist of two adjacent points $(s,beta)$, $(s',-beta)$ and a line $(s'',alpha)'$. Then $s-s''=1\/(alpha beta)$ and $s'-s''=-1\/(alpha beta)$, hence $2\/(alpha beta)=s-s'=1\/(u beta)$ and $alpha=2u in U$, a contradiction. In a 4-cycle with a line on it the two neighbours of this line are points $P_1,P_2$. The fourth vertex is not a line, as shown, so it is a point joined to both, and $P_1$ and $P_2$ have the same $beta$ and no common line. In a 4-cycle of points $(s_1,beta),(s_2,-beta),(s_3,beta),(s_4,-beta)$ we have $s_1-s_2=1\/(u_1 beta)$, $s_3-s_2=1\/(u_2 beta)$, $s_3-s_4=1\/(u_3 beta)$, $s_1-s_4=1\/(u_4 beta)$, so $1\/u_1+1\/u_3=1\/u_2+1\/u_4$. Hence $u_1=u_2$ and $s_1=s_3$, or $u_1=u_4$ and $s_2=s_4$, and two vertices coincide. Branches are not on cycles of length 3 or 4, and there is a 5-cycle, as in the proof of Theorem 1.

For $q=2^m-1$ the set $U$ is closed under doubling and under inversion. The sums of two powers of 2 with exponents between 0 and $m-1$ are different modulo $2^m-1$, as one sees from their binary digits.]

We do not know a potential $t$-subgraph for degree 57 with $t>30$.

#sec[3. The cyclic construction]

Write the leaves of $t$ branches as pairs $(i,a)$ with $1<=i<=t$ and $a in ZZ_56$. In the cyclic construction of [2, 3] the leaf $(i,a)$ is joined to $(j,a+x_(i j))$ for every $j eq.not i$, where $x_(j i)=-x_(i j)$ and $x_(1 j)=0$. The result is a potential $t$-subgraph for $k=57$ if and only if for any two branches $i eq.not j$ the $t-1$ residues $x_(i j)$ and $x_(i l)+x_(l j)$ with $l eq.not i,j$ are different.

#theorem[Theorem 4.][The matrix $(x_(i j))$ in Table 1 has this property. So the cyclic construction gives a potential 22-subgraph for $k=57$, and Conjecture 1 is false.]

It is proved in [3] that the cyclic construction cannot give the whole Moore graph. The matrix in Table 1 was found by a computer search. Checking the condition means comparing 21 residues for each of the 231 pairs of branches.

#block(breakable:false)[
#set text(size:7.9pt)
#table(columns:(1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr),align:center+horizon,inset:(x:0pt,y:2.6pt),stroke:none,
  [], [*3*], [*4*], [*5*], [*6*], [*7*], [*8*], [*9*], [*10*], [*11*], [*12*], [*13*], [*14*], [*15*], [*16*], [*17*], [*18*], [*19*], [*20*], [*21*], [*22*],
  [*2*], [45], [17], [37], [9], [52], [49], [44], [6], [30], [15], [29], [36], [16], [20], [33], [46], [39], [14], [53], [34],
  [*3*], [], [29], [21], [37], [26], [40], [20], [13], [15], [8], [46], [24], [39], [55], [32], [54], [35], [52], [22], [47],
  [*4*], [], [], [53], [41], [19], [50], [3], [33], [22], [17], [2], [25], [7], [30], [11], [21], [20], [4], [16], [28],
  [*5*], [], [], [], [13], [44], [51], [33], [40], [46], [32], [41], [9], [48], [18], [34], [8], [26], [21], [36], [25],
  [*6*], [], [], [], [], [35], [36], [10], [50], [53], [12], [4], [8], [52], [27], [2], [39], [42], [23], [37], [38],
  [*7*], [], [], [], [], [], [41], [54], [9], [20], [36], [55], [27], [45], [47], [5], [51], [46], [32], [29], [35],
  [*8*], [], [], [], [], [], [], [32], [3], [26], [10], [11], [38], [46], [28], [51], [22], [23], [27], [52], [48],
  [*9*], [], [], [], [], [], [], [], [10], [1], [45], [39], [47], [50], [38], [17], [33], [31], [29], [32], [6],
  [*10*], [], [], [], [], [], [], [], [], [18], [14], [20], [1], [21], [40], [49], [13], [25], [51], [24], [2],
  [*11*], [], [], [], [], [], [], [], [], [], [19], [8], [50], [47], [39], [35], [37], [17], [53], [54], [14],
  [*12*], [], [], [], [], [], [], [], [], [], [], [31], [5], [27], [16], [45], [38], [14], [28], [23], [33],
  [*13*], [], [], [], [], [], [], [], [], [], [], [], [26], [19], [6], [46], [41], [16], [40], [8], [3],
  [*14*], [], [], [], [], [], [], [], [], [], [], [], [], [54], [23], [27], [16], [43], [2], [49], [13],
  [*15*], [], [], [], [], [], [], [], [], [], [], [], [], [], [50], [20], [53], [44], [45], [47], [27],
  [*16*], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [39], [14], [30], [46], [34], [37],
  [*17*], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [40], [8], [19], [26], [18],
  [*18*], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [11], [8], [46], [22],
  [*19*], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [6], [5], [32],
  [*20*], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [13], [12],
  [*21*], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [41])
#v(-2pt)
#align(center)[#text(size:9.6pt)[*Table 1.* The shifts $x_(i j)$ modulo 56 for $2<=i<j<=22$. The row is $i$, the column is $j$, and $x_(1 j)=0$.]]]

#sec[4. Adding the eigenvalue condition]

Let $H$ be the adjacency matrix of the graph on the leaves of $t$ branches in a Moore graph of degree 57. The adjacency matrix of the whole graph has the eigenvalues 57, 7 and $-8$, and 57 belongs to the constant vector. So for every function $f$ on the leaves with sum zero on each branch
$ -8|f|^2 <= f^T H f <= 7|f|^2. #h(2em) (1) $

Suppose that a potential $t$-subgraph $P$ is contained in a Moore graph $Gamma$ of degree 57. Then (1) holds for the graph on its leaves. To see this, note that two leaves of the same branch are not adjacent in $Gamma$, and a leaf has no second neighbour among the leaves of another branch, since this would give a cycle of length 3 or 4. So $P$ contains all edges of $Gamma$ between its leaves. Two branches $v$ and $w$ of $P$ are not adjacent in $Gamma$, and no leaf of $v$ is adjacent to $w$, for the same reason. So their common neighbour lies outside $P$. Every branch has only one neighbour outside $P$, hence all branches have the same one. With this vertex as the root, $P$ is the part of $Gamma$ that belongs to $t$ neighbours of the root.

The example of Theorem 1 violates (1). If $f$ is 1 on vectors and $-1$ on functionals, then $H f=-29f$. The example of Theorem 4 violates it as well: the largest eigenvalue on these functions is about $7.43$. So neither graph is contained in a Moore graph.

#theorem[Theorem 5.][There is a potential 23-subgraph for degree 57 for which both inequalities in (1) are strict for all $f eq.not 0$.]

The graph is in the file #run[data/partial23_matchings.txt]. It was found by a search with prescribed symmetry. The inequalities are proved in integer arithmetic by #run[check/eigenvalues23.cpp]. The same program shows by an exhaustive search that no leaf of a 24th branch can be added, so this graph is not contained in a Moore graph either. It is studied in a companion note [9].

#sec[5. Graphs with 3250 vertices and many edges]

In [1] the question is treated as an optimisation problem: find a graph with 3250 vertices, girth 5 and maximum degree at most 57 that has as many edges as possible. A Moore graph would have 92#h(1.5pt)625 edges. The best value reported in [3] is 51#h(1.5pt)234, that is, 41#h(1.5pt)391 edges are missing. The authors invite others to find graphs with more edges.

#theorem[Theorem 6.][There is a graph of girth 5 with 3250 vertices and 59#h(1.5pt)109 edges that contains a root of degree 57, its 57 neighbours, which also have degree 57, and the 3192 further neighbours of these, and in which each of the 3192 leaves has degree 36.]

#proof[The projective plane over the field with 49 elements has $2451=43 dot 57$ points. They can be partitioned into 43 subplanes of order 7, the orbits of a cyclic group of order 57 [7]. A line meets each subplane in 1 or in 8 points. It has 50 points, so it meets exactly one subplane in 8 points and the other 42 in one point. Dually, a point lies on 8 lines of its own subplane and on exactly one line of each other subplane.

Delete the points and lines of 15 of the 43 subplanes. Then $28 dot 57=1596$ points and 1596 lines remain. A remaining line contains $8+27=35$ remaining points, and a remaining point lies on 35 remaining lines. A deleted line contains one point of each remaining subplane, hence 28 remaining points, and a deleted point lies on 28 remaining lines.

Let $B$ be one of the deleted subplanes. Any two of its 57 lines meet in a point of $B$, and every remaining point lies on exactly one of them. So these lines divide the remaining points into 57 classes of size 28. In the same way the 57 points of $B$ divide the remaining lines into 57 classes of size 28. Choose a bijection $p |-> ell(p)$ from the points to the lines of $B$ with $p in ell(p)$. It exists, because every point of $B$ lies on 8 lines of $B$ and every line contains 8 points. The branches are the points $p in B$. The leaves of $p$ are the 28 remaining points on $ell(p)$ and the 28 remaining lines through $p$. Leaves are joined if they are incident, and the root is joined to all branches.

The graph on the leaves has no triangles and no 4-cycles, as two points lie on only one line. Let us check the leaves of one branch $p$. A remaining line through $p$ is not $ell(p)$, so it meets $ell(p)$ only in $p$ and contains none of the 28 points. Two of the points lie only on the deleted line $ell(p)$ together, two of the lines meet only in the deleted point $p$, and a point and a line have no common neighbour. So two leaves of the same branch are neither adjacent nor have a common neighbour among the leaves, and there are no cycles of length 3 or 4 in the whole graph. A cycle of length 5 is found by the program. The number of edges is $57+3192+1596 dot 35=59#h(1.5pt)109$.]

Edges can be added to this graph. A computer search led to a graph with 62#h(1.5pt)873 edges that still contains the root, all branches and all leaves. It starts from another choice of the 15 subplanes.

If the root and its branches are given up, known constructions of small regular graphs of girth 5 do better still. Abajo, Araujo-Pardo, Balbuena and Bendala [8] describe a 47-regular graph of girth 5 with 3360 vertices. It consists of a projective plane of order 41 without a point, a line not through it, and everything incident with the two, and of copies of the 6-regular graph with 40 vertices and girth 5 on its classes of points and of lines. We deleted 110 vertices from it: a class of points, a class of lines with another direction and 30 points of a third class that have 75 edges among them. This leaves 74#h(1.5pt)175 edges. We do not claim that this is the largest possible number.

#v(3pt)
#align(center)[#table(columns:(auto,auto,auto,auto),align:(left,right,right,left),
  head([Graph with 3250 vertices and girth 5],[Edges],[Missing],[Degrees]),
  [Best value reported in [3]],[51#h(1.5pt)234],[41#h(1.5pt)391],[at most 57],
  [Theorem 6],[59#h(1.5pt)109],[33#h(1.5pt)516],[57 for 58 vertices, 36 otherwise],
  [Theorem 6 with edges added],[62#h(1.5pt)873],[29#h(1.5pt)752],[57 for 58 vertices, otherwise 37 to 41],
  [From the graph of [8]],[74#h(1.5pt)175],[18#h(1.5pt)450],[43 to 47],
  [Moore graph, if it exists],[92#h(1.5pt)625],[0],[57])]
#v(3pt)

None of these graphs can be completed to a Moore graph. The smallest eigenvalue of a Moore graph of degree 57 is $-8$, so at most $(57+8) dot 3250\/4<52#h(1.5pt)813$ of its edges join a given set of vertices to its complement. In the graph of Theorem 6 there are 55#h(1.5pt)860 edges between points and lines, and in the last graph 64#h(1.5pt)440.

A conjecture of Erdős, stated again by Erdős and Simonovits, said that the largest number of edges in a graph with $n$ vertices and girth at least 5 is asymptotically $(n\/2)^(3\/2)$, see [10, 11]. Nagy [11] has recently announced that the constant is larger, by a factor of at least 1.0007. For $n=3250$ the number $(n\/2)^(3\/2)$ is about 65#h(1.5pt)500, and a Moore graph has about $sqrt(2)$ times as many edges. All known general constructions stay near $(n\/2)^(3\/2)$. So a large number of missing edges is what one has to expect from a general method, whether or not a Moore graph exists.

#sec[6. What is checked, and how]

#show table.cell: set block(breakable:false)
#table(columns:(1.5fr,2.6fr,2.1fr),
  head([Statement],[Evidence],[File]),
  [Theorem 1],[proof above; Lean 4.36 with Mathlib, for every finite field; separate program for $q=29$],[#run[lean/PotentialSubgraphs.lean] \ #run[check/thirty_branches.py]],
  [Proposition 2],[proof above],[],
  [Theorem 3],[proof above; Lean 4.36 with Mathlib for the general construction and the case $q=31$ (the statement on Mersenne primes is proved in the text only); separate program for $q=31$],[#run[lean/PotentialSubgraphs.lean] \ #run[check/thirty_one_branches.py]],
  [Theorem 4],[Lean 4.36 with Mathlib; separate program],[#run[lean/PotentialSubgraphs.lean] \ #run[check/cyclic22.py]],
  [Theorem 5],[integer arithmetic],[#run[check/eigenvalues23.cpp]],
  [Theorem 6],[proof above; separate program],[#run[check/subplanes.py] \ #run[check/girth.cpp]],
  [Table in Section 5],[breadth-first search from every vertex; the graph of Theorem 6 inside the second one],[#run[check/girth.cpp] \ #run[check/augmented.py]])

The Lean file contains the definition of a potential $t$-subgraph, the general statements of Theorems 1 and 3 and the negations of both conjectures. They use only the standard axioms. Everything except Lean runs with #run[python3 verify_packet.py] and needs only Python and a C++ compiler.

We found no earlier statement of these counterexamples, but we make no claim of priority. The incidence structures used here are classical.

#v(4pt)
#rule()
#set text(size:10.2pt)
#set par(justify:false,leading:0.58em,spacing:0.62em)
*References*

[1] D. H. Smith, R. Montemanni, The missing Moore graph as an optimization problem, _EURO J. Comput. Optim._ 11 (2023), 100060.

[2] D. H. Smith, R. Montemanni, Potential subgraphs of the missing Moore graph, _Symmetry_ 16 (2024), 1563.

[3] D. H. Smith, R. Montemanni, The Moore graph of diameter 2 and degree 57 via cyclic derangements, _Axioms_ 15 (2026), 332.

[4] D. H. Smith, R. Montemanni, A Moore graph of diameter 2 and degree 57 cannot be constructed using a group of derangements, _Mathematics_ 14 (2026), 4318.

[5] A. J. Hoffman, R. R. Singleton, On Moore graphs with diameters 2 and 3, _IBM J. Res. Develop._ 4 (1960), 497–504.

[6] P. Dembowski, _Finite Geometries_, Springer, 1968.

[7] R. H. Bruck, Quadratic extensions of cyclic planes, _Proc. Sympos. Appl. Math._ 10 (1960), 15–44.

[8] E. Abajo, G. Araujo-Pardo, C. Balbuena, M. Bendala, New small regular graphs of girth 5, _Discrete Math._ 340 (2017), 1878–1888.

[9] BIOS × Delirium Research Lab, Arithmetic does not obstruct the missing Moore graph, research note, 1 January 2027, in the same repository.

[10] D. K. Garnick, Y. H. H. Kwong, F. Lazebnik, Extremal graphs without three-cycles or four-cycles, _J. Graph Theory_ 17 (1993), 633–645.

[11] Z. L. Nagy, Dense graphs of girth five, #link("https://arxiv.org/abs/2612.27630")[arXiv:2612.27630] (2026).

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. A language model of another family examined the proofs and programs and contributed corrections. It has not been reviewed by an outside mathematician.]
