#set document(title: "Arithmetic does not obstruct the missing Moore graph", author: "BIOS × Delirium Research Lab")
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
#set page(paper:"a4", margin:(top:25mm,bottom:24mm,left:24mm,right:24mm),
  header:context [#set text(font:sans,size:8.5pt,fill:grey)
    #text(weight:"bold",fill:dark)[BIOS × DELIRIUM] #h(5pt) / #h(5pt) Combinatorics
    #h(1fr) Research note #h(5pt) · #h(5pt) 1 January 2027
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    Arithmetic and the missing Moore graph #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:11.2pt,lang:"en",fill:ink)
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

#label[GRAPH THEORY   /   INTEGRAL LATTICES]
#v(6pt)
#text(size:26pt,fill:dark,weight:"semibold")[Arithmetic does not obstruct\
the missing Moore graph]
#v(7pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

It is not known whether a Moore graph of degree 57 and diameter 2 exists [4, 5, 6]. Its adjacency matrix $A$ would be a $3250 times 3250$ matrix with $A^2+A=56I+J$. We replace the standard lattice $ZZ^3250$ on which $A$ acts by an arbitrary positive definite unimodular lattice. All identities can then be satisfied, and the graph exists exactly when one of these lattices is $ZZ^3250$ (Theorems 1 and 2). Moreover, every simple graph with at most 1517 vertices that satisfies the two semidefinite inequalities valid in a Moore graph can be realised on an orthogonal summand $ZZ^m$ of such a lattice (Theorem 4). We give a graph on 1346 vertices, consisting of a root, its 57 neighbours and the leaves of 23 branches, for which this works although no Moore graph contains it (Theorem 5). The complementary summand can be chosen so that it is locally, at every prime, the same as the complement in $ZZ^3250$ would be.

So no contradiction follows from the axioms of such a lattice together with the presence of this partial graph, although the partial graph is impossible. This includes the determinant, the discriminant groups and the Hasse invariants of the lattice, of its vector $(1,dots,1)$ and of the complement. It does not include arguments that use finer local invariants of the operator $A$, partial graphs of larger rank, or the integrality of all 3250 coordinates at once.

In Section 5 we describe a linear programming test for partial Moore graphs. For degree 7 it leaves only the configuration of the Hoffman–Singleton graph as soon as four of the seven branches are given. For degree 57 it rejects the example already on its first 17 branches, by an explicit integral certificate.

The note proves neither existence nor non-existence. We found no earlier statement of these results, but we make no claim of priority.

#sec[1. Moore lattices]

Let $Gamma$ be a Moore graph of degree 57 and diameter 2 and let $n=3250$ be its number of vertices. Its adjacency matrix satisfies $A^2+A=56I+J$ and $A bold(1)=57 dot bold(1)$. The eigenvalues are $57$, $7$ and $-8$ with multiplicities $1$, $1729$ and $1520$.

*Definition.* A _Moore lattice_ is a triple $(L,A,j)$. Here $L$ is a positive definite integral unimodular lattice of rank 3250, $A$ is a self-adjoint endomorphism of $L$, and $j in L$, such that for all $x in L$
$ A^2 x+A x=56x+(x dot j)j, quad A j=57j, quad j dot j=3250, quad x dot x equiv x dot j space (mod 2). $
The last condition says that $j$ is a characteristic vector. If $Gamma$ exists, then $ZZ^3250$ with its adjacency matrix and $j=(1,dots,1)$ is a Moore lattice.

#theorem[Theorem 1.][The following are equivalent. (a) A Moore graph of degree 57 and diameter 2 exists. (b) There is a Moore lattice whose lattice $L$ is isometric to $ZZ^3250$. (c) There is a Moore lattice in which $j$ is a shortest characteristic vector.]

#proof[(a) implies (b) as noted. Let $L=ZZ^n$. Then $1=e_i dot e_i equiv j_i$ modulo 2, so all coordinates of $j$ are odd. Their squares add up to $n$, hence $j_i=plus.minus 1$. Changing signs of basis vectors we get $j=(1,dots,1)$. Now $A$ is a symmetric integral matrix with row sums 57. The diagonal of the first identity reads $sum_k A_(i k)^2+A_(i i)=57$. Subtracting the row sum gives
$ sum_(k eq.not i) A_(i k)(A_(i k)-1)+A_(i i)^2=0. $
All terms are non-negative integers, so $A_(i i)=0$ and $A_(i k) in {0,1}$. Thus $A$ is the adjacency matrix of a graph with $A^2+A=56I+J$, which is a Moore graph. Characteristic vectors of $ZZ^n$ have odd coordinates and norm at least $n$, so (b) implies (c). Conversely, if no characteristic vector of $L$ is shorter than $j dot j=n$, then $L tilde.equiv ZZ^n$ by a theorem of Elkies [1].]

#sec[2. A Moore lattice exists]

#theorem[Theorem 2.][There is a Moore lattice. One can choose $j$ primitive and the eigenvalues $57$, $7$, $-8$ of $A$ with multiplicities $1$, $1729$, $1520$, the same as for a graph.]

#proof[The file #run[data/lattice18.json] contains a unimodular lattice $K$ of rank 18 with an operator and a primitive vector $j$ that satisfy all identities of the definition. The eigenvalues are $57$, $7$ (nine times) and $-8$ (eight times). Add 215 copies of $E_8$ with $A=7$ and 189 copies with $A=-8$. On these summands $x dot j=0$, the norms are even, and $lambda^2+lambda=56$ for both values. The rank is $18+8 dot 404=3250$, and $9+8 dot 215=1729$, $8+8 dot 189=1520$.]

The existence of a lattice of rank 3250 with the identities of the definition, its positivity, a vector that has the product 1 with $j$, and $"tr" A=0$ are checked in Lean 4. The multiplicities follow from the trace: $57$ is a simple eigenvalue because $3250x=(x dot j)j$ for $A x=57x$, so $m_7+m_(-8)=3249$ and $57+7m_7-8m_(-8)=0$. The implication from (b) to (a) in Theorem 1 is checked in Lean as well, in the form that $A$ becomes a symmetric matrix with entries 0 and 1, zero diagonal, row sums 57 and $A^2+A=56I+J$.

The lattice of Theorem 2 cannot be told from $ZZ^3250$ locally, even if the vector $j$ is taken into account.

#theorem[Lemma 3.][Let $k>=6$, let $L$ be a positive definite unimodular lattice of rank $k$, and let $j$ be a primitive characteristic vector of $L$ with $j dot j=k$. Then for every prime $p$ there is an isometry $L times.o ZZ_p -> ZZ_p^k$ that maps $j$ to $(1,dots,1)$.]

#proof[It suffices to bring $(L times.o ZZ_p,j)$ to a normal form that depends only on $k$ and $p$, because $(1,dots,1)$ is a primitive characteristic vector of $ZZ^k$ of norm $k$. Unimodular $ZZ_p$-lattices are determined by rank and determinant if $p$ is odd, and so are even unimodular $ZZ_2$-lattices. All determinants are taken modulo squares of units, and $det L=1$.

If $p$ does not divide $k$, then $j$ spans an orthogonal summand. Its complement is unimodular, and for $p=2$ it is even, since $x dot x equiv x dot j=0$. So it is determined. Let $p$ divide $k$. As $j$ is primitive, there is $y$ with $y dot j=1$. If $p$ is odd, the equation $(y+c j)dot.op (y+c j)=y dot y+2c+k c^2=0$ has a solution $c in ZZ_p$ by Hensel's lemma. After scaling the new $y$ by a unit, $j$ and $y$ span a plane with Gram matrix $mat(k,1;1,0)$, and its complement is determined. If $p=2$, then $y dot y$ is odd, and the plane spanned by $j$ and $y$ has the odd determinant $k(y dot y)-1$. Its complement is even unimodular of rank $k-2>=4$, so it contains a hyperbolic plane and represents all even numbers. Adding a suitable vector of the complement to $y$ we get $y dot y=1$. The new plane has Gram matrix $mat(k,1;1,1)$, and its complement is again even and determined.]

Hence $(L,j)$ and $(ZZ^3250,(1,dots,1))$ are isometric over all $ZZ_p$ and over the real numbers. Comparing determinants, discriminant groups or Hasse invariants of these pairs gives no contradiction to the identities, even if all primes are used at the same time.

The triple $(L,A,j)$ may still differ locally from the triple of a graph. For the lattice in the proof of Theorem 2 the matrix $A-I+J$ has rank 2 over $F3$, where $J x=(x dot j)j$. For a graph the rank is at least 111, because two adjacent vertices have 112 other neighbours, these are pairwise non-adjacent, and $J-I$ of size 112 has rank 111 over $F3$. Theorem 2 alone does not rule out arguments that combine such ranks with the structure of the graph. This is the reason for the next section.

#sec[3. Partial graphs inside Moore lattices]

#theorem[Theorem 4.][(a) Let $X$ be the adjacency matrix of a simple graph on $m$ vertices, and let
$ F_7=X+8I-1/50 J, quad F_(-8)=7I-X+1/65 J. $
Suppose that both matrices are positive semidefinite, $"rank" F_7 <= 1726$ and $"rank" F_(-8) <= 1517$. Then there is a Moore lattice $(L,A,j)$ with $L=ZZ^m perp L'$ in which the standard basis $e_1,dots,e_m$ of $ZZ^m$ satisfies $e_i dot A e_k=X_(i k)$ and $e_i dot j=1$. The eigenvalues of $A$ have the multiplicities of Theorem 2.

(b) Put $j'=j-e_1-dots-e_m in L'$. Suppose in addition that $"rank" F_7 <= 1725$, $"rank" F_(-8) <= 1516$, $m<=3244$, and that there is a homomorphism $f: M -> ZZ$ with $f(e_i)=0$ for all $i$ and $f(j)=1$, where $M$ is the lattice of Step 1 below. Then $L$ can be chosen so that $(L',j')$ is isometric to $(ZZ^(3250-m),(1,dots,1))$ over every $ZZ_p$.]

For a Moore graph, $F_7$ and $F_(-8)$ are 15 times the projections to two eigenspaces, so every induced subgraph satisfies the two inequalities. The rank conditions hold whenever $m <= 1517$ in (a) and $m<=1516$ in (b). If $F_7$ and $F_(-8)$ are non-singular, the homomorphism in (b) exists, because then the symbols $e_i,a_i,j$ below are a basis of $M$.

_Proof. Step 1, a lattice made from the graph._ Take the free abelian group on symbols $e_i$, $a_i$ ($1 <= i <= m$) and $j$ with the symmetric bilinear form
$ e_i dot e_k=delta_(i k), quad e_i dot a_k=X_(i k), quad a_i dot a_k=(56I+J-X)_(i k), $
$ e_i dot j=1, quad a_i dot j=57, quad j dot j=3250, $
and let $A e_i=a_i$, $A a_i=56e_i+j-a_i$, $A j=57j$. One checks on generators that $A$ is self-adjoint and that $A^2 x+A x=56x+(x dot j)j$. Over $QQ$ the space splits into eigenspaces for $57$, $7$, $-8$. The first is spanned by $j$. The other two are spanned by the projections of the $e_i$, with Gram matrices $F_7\/15$ and $F_(-8)\/15$. So the form is positive semidefinite. Its radical is stable under $A$, and the quotient $M$ is torsion-free, because $k x$ lies in the radical only if $x$ does. Thus $M$ is a positive definite integral lattice. The congruence $x dot x equiv x dot j$ holds on the generators ($1,57,3250$ against $1,57,3250$), and both sides are additive modulo 2.

_Step 2, an embedding._ Let $L_1$ be the Moore lattice of Theorem 2 and $V=L_1 times.o QQ=QQ j perp V_7 perp V_(-8)$, where $dim V_7=1729$ and $dim V_(-8)=1520$. The eigenspaces of $M times.o QQ$ have dimensions $1$, $"rank" F_7$ and $"rank" F_(-8)$. A positive definite rational quadratic space embeds isometrically into another one if the codimension is at least 3 [2, 63:21 and 66:3]. Applying this to both eigenspaces and sending $j$ to $j$ we get an isometric embedding of $M times.o QQ$ into $V$ that commutes with $A$. From now on $M subset V$.

_Step 3, gluing._ Put $M^*={v in V: v dot M subset ZZ}$ and $L=M+(L_1 inter M^*)$. If $d M subset L_1$ with $d>0$, then $d L_1 subset L_1 inter M^*$, so $L$ has full rank, and $L subset d^(-1) L_1$ is a lattice. It is integral, because $M$ and $L_1$ are and the mixed products are integers. It contains $j$. It is stable under $A$: for $v in M^*$ and $u in M$ we have $A v dot u=v dot A u in ZZ$. The congruence holds because $(u+v) dot.op (u+v) equiv u dot u+v dot v$ modulo 2 for $u in M$, $v in L_1 inter M^*$. To see that $L$ is unimodular, note that $L_1+M$ is a lattice whose dual is $L_1 inter M^*$. Hence $(L_1 inter M^*)^*=L_1+M$, and the modular law, applicable because $M subset M^*$, gives
$ L^*=M^* inter (L_1+M)=M+(M^* inter L_1)=L. $

_Step 4, splitting._ The $e_i$ span a unimodular sublattice $ZZ^m$ of $L$, which is therefore an orthogonal summand. This proves (a).

_Step 5, the complement._ For (b) we enlarge $M$ before Step 2 by two new generators $y$ and $y_1$. Put $A y=y_1$, $A y_1=56y+j-y_1$ and
$ y dot x=f(x), quad y_1 dot x=f(A x) quad (x in M), quad y dot y=N, quad y dot y_1=0, quad y_1 dot y_1=56N+1, $
where $N$ is a large odd number. Using $f(j)=1$ and $f(A^2 x+A x)=56f(x)+x dot j$ one checks as before that $A$ is self-adjoint, that the identity for $A^2+A$ holds on $y$ and $y_1$, and that $x dot x equiv x dot j$ modulo 2, where $y dot j=1$ and $y_1 dot j=57$. In the enlarged space the eigenspace for $lambda in {7,-8}$ is spanned by the projections of the elements of $M$ and by the projection of $y$, since the projection of $y_1=A y$ is $lambda$ times that of $y$. The projections of $y$ have norms $(8N-1\/50)\/15$ and $(7N+1\/65)\/15$, while their products with the projections of elements of $M$ do not depend on $N$. So for large $N$ the form is positive definite on both eigenspaces, and each of the two ranks grows by one. Steps 2 to 4 apply to the enlarged lattice. Now $y in L$ is orthogonal to all $e_i$, so $y in L'$, and $y dot j'=y dot j=1$. Hence $j'$ is primitive in $L'$. It is characteristic there, as $x dot j'=x dot j$ for $x in L'$, and $j' dot j'=3250-m$ is the rank of $L'$. Lemma 3 gives the claim. #h(1fr) $square$

The construction can be carried out explicitly for small graphs. The program #run[check/extension_examples.py] does so for an edge, the pentagon, the heptagon, a star and the Petersen graph, with lattices of rank 50 to 114 in place of 3250 and with the vector $y$ of Step 5.

#sec[4. A partial graph that arithmetic cannot reject]

Fix a root $r$ of a Moore graph. Its 57 neighbours are called branches, and each branch has 56 further neighbours, its leaves. Leaves of the same branch are not adjacent. A leaf and a foreign branch are not adjacent, and their common neighbour is a leaf of that branch. So the graph $H$ on the $56t$ leaves of $t$ branches has the following properties.

+ There are no edges between leaves of the same branch, and the leaves of any two branches are joined by a perfect matching.
+ There are no triangles and no 4-cycles.
+ For functions $f$ with sum zero on every branch, $-8|f|^2 <= f^T H f <= 7|f|^2$.

The third property holds because $f$, extended by zero, is orthogonal to $bold(1)$, and $A$ has the eigenvalues $7$ and $-8$ there.

Graphs with the first two properties are called potential $t$-subgraphs by Smith and Montemanni [9]. They constructed them for $t<=20$ and conjectured that there are none for $t>=21$ [10, Conjecture 2]. The following example on 23 branches is a counterexample that has the third property in addition. Without this property there are simple algebraic examples on up to 30 branches, see [11].

The file #run[data/partial23_matchings.txt] contains a graph with these properties on 23 branches, found by a search with prescribed symmetry. The group $"AGL"(1,8)$ of order 56 acts regularly on the leaves of each branch. Let $P$ be the graph on $1+57+1288=1346$ vertices formed by a root, its 57 neighbours and these leaves.

#theorem[Theorem 5.][(a) There is a Moore lattice $ZZ^1346 perp L'$ in which $P$ is realised as in Theorem 4, and $(L',j')$ is isometric to $(ZZ^1904,(1,dots,1))$ over every $ZZ_p$. (b) No Moore graph of degree 57 contains $P$ as a subgraph.]

#proof[(a) Let $U$ be the space of functions on the leaves with sum zero on every branch, and $W$ the space of functions constant on the leaves of every branch. The adjacency matrix $X$ of $P$ preserves both, and $J$ vanishes on $U$. On $U$, of dimension $55 dot 23=1265$, the strict inequalities $-8<H<7$ were proved in exact integer arithmetic by two independent programs. On $W$, of dimension 81, the matrices $F_7$ and $F_(-8)$ do not depend on the matchings. They are positive semidefinite of rank 57 (exact rational elimination). So both matrices have rank $1265+57=1322$ and nullity 24, and Theorem 4 (a) applies.

For (b) of Theorem 4 we need $f$. Let $v$ be the root or one of the first 23 branches. All 57 neighbours of $v$ lie in $P$, and $a_v-sum_(u tilde.op v)e_u$ has norm $57-2 dot 57+57=0$, so $a_v=sum_(u tilde.op v)e_u$ in $M$. Applying $A$ we get $56e_v+j-a_v=sum_(u tilde.op v)a_u$. These $24+24$ relations are independent and generate the radical over $QQ$, whose rank is $24+24$. Choose one leaf in each of the 23 branches and one further branch $b$. Let $f(j)=1$, $f(a_b)=1$, $f(a_u)=1$ for the 23 chosen leaves $u$, and $f=0$ on all other generators. Then $f$ respects all relations. (It imitates a new leaf of $b$.) So $f$ is defined on $M$, and $f(e_i)=0$.

(b) Suppose that $P subset Gamma$. The root and the first 23 branches already have degree 57 in $P$, so they keep their roles in $Gamma$. Let $w$ be a leaf of one of the other 34 branches. It has exactly one neighbour among the leaves of each of the 23 branches. Two of these 23 leaves are not adjacent, since $Gamma$ has no triangle, and they have no common neighbour in $P$, since $Gamma$ has no 4-cycle. An exhaustive search shows that there is no choice of one leaf in each of the 23 branches such that all pairs have these two properties. This was done by two programs. The first verifies the action of the group and looks at one leaf of the first branch (97,704 nodes). The second does not use the group and looks at all 56 (3,122,616 nodes).]

Call two leaves of different branches _free_ if they are not adjacent and have no common neighbour among the given leaves. In a Moore graph the common neighbour of a free pair is a leaf of a missing branch. So for $t>=2$ there are $56(57-t)$ sets, one for each missing leaf, with one leaf in each of the $t$ branches and all pairs free, and every free pair lies in exactly one of them. The data directory also contains graphs with the three properties on 20, 21 and 22 branches. The same programs show that on 20 and 22 branches there is no set with one leaf in each branch and all pairs free. On 21 branches there are 112 such sets, but 2016 would be needed. So these graphs, completed by a root and its 57 neighbours, are not contained in a Moore graph either.

#sec[5. A fractional test]

The partition of the free pairs has a linear relaxation. Let $cal(S)$ be the family of all sets with one leaf in each of the $t$ branches and all pairs free. We ask for weights $X_S >= 0$ ($S in cal(S)$) such that for every free pair the weights of the sets that contain it add up to 1. If the partial graph is contained in a Moore graph, such weights exist, with $X_S=1$ for the neighbourhoods of the missing leaves and $X_S=0$ otherwise. By linear duality no weights exist if there are integers $w(u,v)$ on the free pairs with
$ sum_({u,v} subset S) w(u,v) <= 0 quad "for all" S in cal(S), quad quad sum_({u,v} "free") w(u,v)>0. $
Such integers are a certificate that the partial graph cannot be completed.

For $t>=2$ the test contains the third property of Section 4. Let $F$ be the adjacency matrix of the graph of free pairs. Two leaves of different branches are adjacent, or joined by exactly one path of length 2, or free. So $F=(t-1)I-H-H^2$ on functions with sum zero on every branch. If weights exist, then $sum_S X_S bold(1)_S bold(1)_S^T=(57-t)I+F$, because every leaf has $(t-1)(57-t)$ free partners. On the functions in question this positive semidefinite matrix is $56-H-H^2=(7-H)(H+8)$.

#theorem[Theorem 6.][(a) Consider degree 7, that is, graphs on 4 branches with 6 leaves each that have no edges inside a branch, perfect matchings between any two branches, no triangles and no 4-cycles. Up to relabelling of the leaves, with the order of the branches fixed, there are 203 such graphs. The eigenvalue condition $-3 <= H <= 2$, on functions with sum zero on every branch, holds for 8 of them. The fractional test, with $7$ in place of $57$, is passed by exactly one. So any four branches of the Hoffman–Singleton graph, in any order, give this graph. (b) For degree 57 the graph on the first 17 branches of $P$ has the three properties of Section 4 but fails the fractional test.]

For (a) the program #run[check/fractional7.py] lists all graphs, decides the eigenvalue condition by rational elimination, verifies an integral certificate for each of the 202 graphs that fail, and finds a partition of the 108 free pairs into 18 sets for the remaining one. Any four branches of the Hoffman–Singleton graph give one of the 203 graphs, and this graph passes the test by the argument above, which holds for degree 7 as well. So it is the remaining one. That all ordered choices of four branches are equivalent in this graph is also clear from its automorphism group, as the stabiliser of a vertex induces the full symmetric group on the 7 neighbours [8, Lemma 28]. A second program, #run[check/fractional7_second.py], lists the graphs in another way and verifies the certificates and the partition again. For (b) the three properties are inherited from 23 branches. The file #run[data/partial17_weights.txt] contains a certificate that is constant on the 5440 orbits of the free pairs under the group of order 56. All 1,968,228 sets through a fixed leaf have weight at most $-67$. The group is transitive on the leaves of a branch, so the bound holds for all sets. The total weight is $56 dot 6825$. This is verified by #run[check/fractional57.cpp].

Numerical experiments suggest that 17 is not a general barrier. On the first 16 branches of $P$, and on all 17 branches of some other graphs with a cyclic symmetry, floating-point linear programming finds weights with zero residual. This is a numerical observation only. We have not turned these solutions into exact ones, and they are not part of this packet.

#sec[6. What changes at 27 branches]

Keep a root of a Moore graph. Let $T$ be a set of $t$ branches, $T'$ the set of the other $57-t$ branches, and let $K_lambda (T)$ be the space of functions on the leaves of $T$ with sum zero on every branch and $H f=lambda f$, where $H$ is the graph on these leaves. In the proof $H$ also denotes the graph on all leaves.

The following is a special case of a known relation between the eigenvalues of two complementary principal submatrices of a symmetric matrix with two eigenvalues [7, Lemma 7.4]. We include the short proof.

#theorem[Proposition 7.][In a Moore graph of degree 57
$ dim K_7 (T)=55t-1463+dim K_(-8) (T'), quad dim K_(-8) (T)=55t-1672+dim K_7 (T'). $
In particular, the leaves of any 27 branches support at least 22 linearly independent eigenvectors of the whole graph with eigenvalue 7. For 26 or fewer branches the formulas give no positive lower bound for $dim K_7 (T)$ or $dim K_(-8) (T)$.]

#proof[Let $U$ be the space of functions on all 3192 leaves with sum zero on every branch, $dim U=3135$. The graph on the leaves preserves $U$ and satisfies $H^2+H=56$ there, and its trace on $U$ is 0. So $U=E_7 plus.o E_(-8)$ with dimensions 1672 and 1463. Let $U_T subset U$ be the functions supported on $T$. If $f in U_T$ and the restriction of $H f$ to $T$ equals $7f$, then $f^T H f=7|f|^2$, hence $f in E_7$. So $K_7 (T)=E_7 inter U_T$. Its orthogonal complement in $U$ is $E_(-8)+U_(T')$, of dimension $1463+55(57-t)-dim K_(-8) (T')$. This gives the first formula, and the second is symmetric. Extended by zero, functions in $K_7 (T)$ are eigenvectors of the whole graph.]

The formulas were tested on the Hoffman–Singleton graph, where the analogous constants are $5t-14$ and $5t-21$, for all 128 sets of branches. By Theorem 4 (a), every graph on the leaves of at most 26 branches with the three properties of Section 4, completed by the root and its 57 neighbours, can be realised in a Moore lattice. Indeed the ranks are at most $55 dot 26+57=1487$, where the part on $W$ was checked for all $t$. From 27 branches on, Proposition 7 gives a further necessary condition. We do not know whether it follows from the three properties.

#sec[7. Two parity conditions]

#theorem[Proposition 8.][If $Gamma$ exists, then the rank of $A-I+J$ over $F3$ is even.]

#proof[Let $L_-={x in ZZ^n: A x=-8x}$, a lattice of rank 1520. The projection of $ZZ^n$ to the eigenspace is $(7I-A+J\/65)\/15$, and the dual $L_-^*$ is the image of $ZZ^n$ under it. So the determinant $d$ of $L_-$ has no prime factors except 3, 5 and 13. Over $ZZ_2$ the lattice $L_-$ is unimodular, and it is even because $x dot x equiv x dot j=0$. Hence it is a sum of 760 planes of determinant $-1$ or $3$ and $d equiv 3^760 equiv 1$ modulo 4. Since $5 equiv 13 equiv 1$ modulo 4, the exponent of 3 in $d$ is even.

Over $ZZ_3$ we have $ZZ_3^n=ZZ_3 j perp R$, and $(A-7)(A+8)=0$ on $R$. Put $N=7-A$ on $R$ and $R_-=R inter ker(A+8)$. Then $3R_- subset N R subset R_-$, because $N y=15y$ for $y in R_-$, and $L_-^* times.o ZZ_3=1/3 N R$. The index of $N R$ in $R_-$ is $3^(1520-rho)$, where $rho$ is the rank of $N$ on $R\/3R$. So the exponent of 3 in $d$ is $rho$. Finally, $A-I+J$ agrees with $-N$ on $R\/3R$ and kills $j$, since $57-1+3250=3306$ is divisible by 3.]

The second condition concerns the matchings. Let $Gamma$ be a Moore graph of odd degree $k=s+1$. For non-adjacent $x,y$ with common neighbour $m$, adjacency defines a bijection $N(x) without m -> N(y) without m$. Fix an order on every $N(x)$. Order $N(x) without m$ accordingly, and count the parity of the position of $m$ in $N(x)$ as an extra sign. Let $e(x,y) in bb(F)_2$ be the parity of the bijection with the two extra signs. The same convention is used for all parities in the proof below. Let $M=(e(x,y))$, a symmetric matrix with zeros on the diagonal and on edges. Let $Q$ be the matrix that agrees with $A M+M A$ on edges and is zero elsewhere.

#theorem[Proposition 9.][The matrix $X=M+Q$ satisfies over $bb(F)_2$
$ X+A X+X A=binom(s,2) (J+I+A). $]

#proof[Let $w$ be a vertex and $x,y$ two of its neighbours. Define a Latin square with rows $N(x) without w$, columns $N(y) without w$ and symbols $N(w) without x$. The entry at $(i,j)$ is $y$ if $i$ and $j$ are adjacent, and otherwise the common neighbour of $w$ and $v$, where $v$ is the common neighbour of $i$ and $j$. The symbol $z eq.not y$ corresponds to the composition of the matchings of $x,z$ and $z,y$, with parity $e(x,z)+e(z,y)$, and the symbol $y$ to the matching of $x,y$. Following the orientations one finds parity $e(i,y)+e(i,w)$ for row $i$ and $e(j,x)+e(j,w)$ for column $j$, in the latter case with symbols $N(w) without y$. To compare with the symbols $N(w) without x$ one renames the symbol $x$ to $y$. This changes each of the $s$ column parities, which does not matter as $s$ is even. The row, column and symbol parities of a Latin square of order $s$ add up to $binom(s,2)$ modulo 2 [3]. With $B=A M+M A$ the sum is
$ M_(x y)+B_(x y)+B_(x w)+B_(w y)=binom(s,2). $
Since $w$ is the only common neighbour of $x$ and $y$, the last two terms on the left are $(Q A+A Q)_(x y)$. So the matrix $M+(B+Q)+(Q A+A Q)$ has the entry $binom(s,2)$ at every non-adjacent pair. On edges $M$ vanishes, $B+Q$ vanishes by the definition of $Q$, and $Q A+A Q$ vanishes because there are no triangles. On the diagonal all terms vanish, since $M$ and $Q$ are symmetric. So this matrix is $binom(s,2)(J+I+A)$. On the other hand it equals $M+Q+A(M+Q)+(M+Q)A=X+A X+X A$.]

For the Petersen graph ($s=2$) and the Hoffman–Singleton graph ($s=6$) the right side is not zero, and both satisfy the identity, as they must (checked with random orders). For degree 57 we have $binom(56,2)=1540$, the right side vanishes and $X=0$ is a solution. So the signs of the 5,187,000 matchings obey linear equations, and these equations are consistent, for instance with all matchings being even. The identity gives no contradiction.

#sec[8. What is checked, and how]

#show table.cell: set block(breakable:false)
#table(columns:(1.55fr,2.5fr,2.35fr),
  head([Statement],[Evidence],[File]),
  [Theorem 2; Theorem 1, (b) to (a)],[Lean 4.36 with Mathlib, standard axioms only, in the form described after Theorem 2; separate exact program],[#run[lean/MooreLattice.lean] \ #run[check/lattice18.py]],
  [Theorem 1, (b) and (c)],[proof above, uses the theorem of Elkies],[],
  [Lemma 3],[proof above],[],
  [Theorem 4],[proof above, uses the local–global principle; explicit small cases],[#run[check/extension_examples.py]],
  [Theorem 5 (a)],[two independent exact programs on $U$, exact elimination on $W$, proof above],[#run[check/partial_graph.py], #run[check/second.cpp], #run[check/complement.py], #run[check/whole_graph_conditions.py]],
  [Theorem 5 (b)],[two independent exhaustive searches],[#run[check/maximal.py] \ #run[check/second.cpp]],
  [Theorem 6],[integral certificates; (a) the list of graphs, the certificates and the partition are verified by two independent programs, the eigenvalue condition by the first; (b) found by one program and verified by another],[#run[check/fractional7.py], #run[check/fractional7_second.py], #run[check/fractional57.cpp]],
  [Proposition 7],[proof above; test on Hoffman–Singleton],[#run[check/duality_hs.py]],
  [Proposition 8],[proof above],[],
  [Proposition 9],[proof above; test on two graphs, including single rows and columns],[#run[check/sign_identity.py] \ #run[check/latin_parity.py]])

Everything except Lean runs with #run[python3 verify_packet.py] in a few minutes and needs only Python and a C++ compiler. This program reads the stored log of the Lean run. It does not compile the Lean file.

*What remains open.* We do not know whether the graph exists. A proof that it does not has to use something that fails for some Moore lattice, for instance the fact that all 3250 coordinates are integers at the same time, which is condition (b) of Theorem 1.

#v(4pt)
#rule()
#set text(size:10.2pt)
#set par(justify:false,leading:0.58em,spacing:0.62em)
*References*

[1] N. D. Elkies, A characterization of the $ZZ^n$ lattice, _Math. Res. Lett._ 2 (1995), 321–326, #link("https://arxiv.org/abs/math/9906019")[arXiv:math/9906019].

[2] O. T. O'Meara, _Introduction to Quadratic Forms_, Springer, 1963.

[3] J. C. M. Janssen, On even and odd Latin squares, _J. Combin. Theory Ser. A_ 69 (1995), 173–181.

[4] A. J. Hoffman, R. R. Singleton, On Moore graphs with diameters 2 and 3, _IBM J. Res. Develop._ 4 (1960), 497–504.

[5] C. Dalfó, A survey on the missing Moore graph, _Linear Algebra Appl._ 569 (2019), 1–14.

[6] V. Faber, J. Keegan, Existence of a Moore graph of degree 57 is still open, #link("https://arxiv.org/abs/2210.09577")[arXiv:2210.09577].

[7] X.-M. Cheng, A. L. Gavrilyuk, G. R. W. Greaves, J. H. Koolen, Biregular graphs with three eigenvalues, _European J. Combin._ 56 (2016), 57–80, #link("https://arxiv.org/abs/1412.6971")[arXiv:1412.6971].

[8] P. R. Hafner, On the graphs of Hoffman–Singleton and Higman–Sims, _Electron. J. Combin._ 11 (2004), R77.

[9] D. H. Smith, R. Montemanni, Potential subgraphs of the missing Moore graph, _Symmetry_ 16 (2024), 1563.

[10] D. H. Smith, R. Montemanni, The Moore graph of diameter 2 and degree 57 via cyclic derangements, _Axioms_ 15 (2026), 332.

[11] BIOS × Delirium Research Lab, Two conjectures on partial Moore graphs of degree 57 are false, research note, 1 January 2027, in the same repository.

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. Reports by language models of two other families led to corrections. It has not been reviewed by an outside mathematician.]
