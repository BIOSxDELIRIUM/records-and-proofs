#set document(title: "Unitary Moore graphs", author: "BIOS × Delirium Research Lab")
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
#set page(paper:"a4", margin:(top:22mm,bottom:20mm,left:23mm,right:23mm),
  header:context [#set text(font:sans,size:8.5pt,fill:grey)
    #text(weight:"bold",fill:dark)[BIOS × DELIRIUM] #h(5pt) / #h(5pt) Algebraic graph theory
    #h(1fr) Research note #h(5pt) · #h(5pt) 1 January 2027
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    Unitary Moore graphs #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10pt,lang:"en",fill:ink)
#set par(justify:true,leading:0.64em,spacing:0.84em)
#set math.equation(numbering:none)
#show math.equation.where(block:true):set block(above:0.75em,below:0.75em)
#show link: set text(fill:accent)
#let sec(t) = block(above:1.45em,below:0.6em,sticky:true)[#text(font:sans,weight:"bold",size:12.5pt,fill:dark,t)]
#let theorem(a,b) = block(breakable:false,width:100%,fill:light,inset:(x:11pt,y:9pt),stroke:(left:2pt+accent),above:10pt,below:11pt)[#text(fill:accent,weight:"bold")[#a] #b]
#let proof(body) = [#text(style:"italic")[Proof.] #body #h(1fr) $square$]
#let run(body)=text(font:"Menlo",size:8.5pt,fill:dark,body)
#let head(..args) = table.header(..args.pos().map(t=>table.cell(fill:dark)[#text(font:sans,weight:"bold",size:9pt,fill:white,t)]))
#set table(stroke:(x:none,y:0.48pt+linec),align:left+horizon,inset:(x:6pt,y:5.2pt))
#show table: set par(justify:false)
#show table: set text(size:10.4pt)




#label[ALGEBRAIC GRAPH THEORY   /   MOORE GRAPHS]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[Unitary Moore graphs]
#v(2pt)
#text(size:13pt,fill:grey)[The equation of the missing graph of degree 57 has solutions in unitary matrices]
#v(8pt)
A Moore graph of degree 57 and diameter 2 would have 3250 vertices. It is the last open case in the list of Hoffman and Singleton @hs, and nobody knows whether it exists. Such a graph is a set of perfect matchings that satisfy one matrix equation. We keep the equation and allow unitary matrices in place of the matchings. Then there are solutions of degree 57, and of every degree $q^2+q+1$. The known graphs of degrees 3 and 7 are the first two members of an infinite family, and tripling the Hoffman–Singleton solution gives a solution of degree 57. The price is the size of the matrices. For the graph of degree 57 it would be 55, and for our solution it is 92820.

#sec[1. Results]
Let $k>=3$ and $r>=1$. A _unitary Moore graph_ of degree $k$ and size $r$ is a family of unitary $r times r$ matrices $U_(i j)$, one for each ordered pair of different $i,j in {1,...,k}$, with $U_(j i)=U_(i j)^*$ and
$ U_(i j)+sum_(l!=i,j) U_(i l) U_(l j)=0 quad "for all" i!=j. quad quad (1) $
Section 2 explains the name: a Moore graph of degree $k$ and diameter 2 is the same as a unitary Moore graph of size $k-2$ whose matrices are permutation matrices of $k-1$ points, restricted to the vectors with sum zero.

#theorem([Theorem 1 (degrees and sizes).])[If a unitary Moore graph of degree $k$ and size $r$ exists, then $k=q^2+q+1$ for an integer $q>=1$, and $r$ is a multiple of $(2q+1)\/g$, where $g=3$ if $q equiv 1 thick (mod 3)$ and $g=1$ otherwise.]

This is the argument of Hoffman and Singleton. For $r=k-2$ it gives their theorem that $k$ is 3, 7 or 57.

#theorem([Theorem 2 (every degree).])[For every $q>=1$ there is a unitary Moore graph of degree $k=q^2+q+1$ that is invariant under all permutations of the $k$ indices. Its size is the dimension of the irreducible representation of the symmetric group $S_(k-1)$ with the Young diagram of $q+1$ rows of length $q$. For $q=1$ and $q=2$ it is the Petersen graph and the Hoffman–Singleton graph.]

#theorem([Theorem 3 (tripling).])[If there is a unitary Moore graph of degree $kappa$ and size $s$, then there is one of degree $9 kappa-6$ and size $s binom(3 kappa-3, kappa-1)$.]

The degrees 3 and 7 of the known graphs become 21 and 57. In terms of $q$ the step is $2q+1=3(2p+1)$; for degree 57 this is $15=3 dot 5$, where 3 and 5 belong to the degrees 3 and 7.

#theorem([Theorem 4 (degree 21).])[There is a unitary Moore graph of degree 21 and size 3. By Theorem 1 no smaller size is possible.]

There is no Moore graph of degree 21. The solution is a Hermitian $63 times 63$ matrix of zeros and sixth roots of unity, and Section 6 gives it in one line.

#table(columns:(auto,auto,auto,1fr),
 head([$q$],[degree],[size is a multiple of],[sizes in this note]),
 [1],[3],[1],[1, the Petersen graph],
 [2],[7],[5],[5, the Hoffman–Singleton graph],
 [3],[13],[7],[462 (Theorem 2)],
 [4],[21],[3],[3 (Theorem 4)],
 [5],[31],[11],[396499770810 (Theorem 2)],
 [7],[57],[5],[92820 (Theorem 3); 32103104214166146088869942000 (Theorem 2)])

*Earlier work.* Families of this kind are known as equi-isoclinic tight fusion frames. Godsil and Hensel @gh found their connection with covers of complete graphs, and Fickus, Iverson, Jasper and Mixon developed it @fijm1. A unitary Moore graph of degree $k=q^2+q+1$ and size $r$ is the same as $k$ subspaces of dimension $r$ in $CC^d$, $d=r k(q+1)\/(2q+1)$, such that the angle between any line of one subspace and its projection to another subspace has cosine $1\/(q+1)$. The existence statement in Theorem 2 is a special case of Theorem 5.3 in @fijm2; we give a short proof. We have not found the connection with Moore graphs, the tripling or the example of degree 21 in the literature, and we make no claim of priority.

#sec[2. Graphs and matrices]
Let $Gamma$ be a Moore graph of degree $k>=3$ and diameter 2: it has $k^2+1$ vertices, no triangles and no quadrilaterals, and any two non-adjacent vertices have exactly one common neighbour. Choose a vertex $o$ with neighbours $1,...,k$. Besides $o$ the vertex $i$ has $k-1$ neighbours, the _leaves_ of branch $i$. Each leaf of branch $i$ has exactly one neighbour in branch $j!=i$, so the edges between the two branches form a perfect matching with a permutation matrix $P_(i j)$ of size $k-1$, and $P_(j i)=P_(i j)^T$. Leaves $x$ of branch $i$ and $y$ of branch $j!=i$ are either adjacent or have one common neighbour, which is a leaf of a third branch. So
$ P_(i j)+sum_(l!=i,j) P_(i l) P_(l j)=J, quad quad (2) $
where $J$ is the matrix of ones. Let $W$ be the space of vectors with sum zero in $CC^(k-1)$. Its dimension is $k-2$, the permutation matrices act on $W$ as unitary maps $U_(i j)$, and $J$ acts as zero. This gives (1).

Conversely, let $P_(i j)$ be permutation matrices of size $k-1$ with $P_(j i)=P_(i j)^T$ whose restrictions to $W$ satisfy (1). The left side of (2) is zero on $W$ and multiplies the vector of ones by $1+(k-2)=k-1$, so it equals $J$. Together with $o$ and the branches the matchings then form a graph with $1+k+k(k-1)=k^2+1$ vertices of degree $k$ in which any two non-adjacent vertices have exactly one common neighbour and adjacent vertices have none. This is a Moore graph.

#sec[3. Proof of Theorem 1]
Let $H$ be the block matrix with blocks $U_(i j)$ and zero blocks on the diagonal. It is Hermitian. The diagonal blocks of $H^2$ are $sum_l U_(i l) U_(i l)^*=(k-1)I$, and by (1) the other blocks of $H^2$ are $-U_(i j)$. So (1) means
$ H^2+H=(k-1)I. quad quad (3) $
The eigenvalues are $(-1 plus.minus sqrt(4k-3))\/2$, with multiplicities $a$ and $b$, $a+b=r k$. The trace of $H$ is zero, hence $(a-b) sqrt(4k-3)=r k>0$. So $sqrt(4k-3)$ is rational, it is an odd integer $2q+1$, and $k=q^2+q+1$. Here $q>=1$ because $k>=3$. The eigenvalues are $q$ and $-q-1$, and $a q=b(q+1)$ gives $a=r k(q+1)\/(2q+1)$. Since $q+1$ and $2q+1$ are coprime, $2q+1$ divides $r k$. From $4k=(2q+1)^2+3$ the greatest common divisor $g$ of $2q+1$ and $k$ divides 3, and it is 3 exactly when $q equiv 1 thick (mod 3)$. So $(2q+1)\/g$ divides $r$. $square$

For $r=k-2$ we have $16k(k-2)=((2q+1)^2+3)((2q+1)^2-5)$, so $2q+1$ divides 15 and $k$ is 3, 7 or 57.

#sec[4. Every degree: proof of Theorem 2]
Let $n=q(q+1)=k-1$, and let $M$ be the irreducible representation of $S_n$ for the Young diagram with $q+1$ rows of length $q$.

#theorem([Lemma 1.])[For every $i<=n$ the sum of the $n-1$ transpositions $(i thin l)$, $l<=n$, $l!=i$, acts on $M$ as $-1$.]
#proof[All these sums are conjugate, so let $i=n$. The sum is then a Jucys–Murphy element. It acts on the part of $M$ that belongs to a diagram with one box removed as the content of this box, its column minus its row @ov. A rectangle has only one removable box, the corner in row $q+1$ and column $q$, with content $-1$.]

Let $V=V_1 plus.o dots.c plus.o V_k$ be the representation of $S_k$ induced from $M$, where $V_k=M$ and $pi V_i=V_(pi(i))$ for $pi in S_k$. Let $U_(i j): V_j -> V_i$ be the action of the transposition $(i thin j)$. These maps are unitary, $U_(j i)=U_(i j)^*$, and $pi U_(i j) pi^(-1)=U_(pi(i) pi(j))$, which is the invariance under $S_k$. So it is enough to check (1) for $j=k$. The permutations satisfy $(i thin l)(l thin k)=(i thin k)(i thin l)$. For $v in V_k=M$ and $i<k$ this gives
$ U_(i k) v+sum_(l!=i,k) U_(i l) U_(l k) v=(i thin k) (v+sum_(l<k, thin l!=i) (i thin l) v)=0 $
by Lemma 1. This proves the existence. If $V_i$ is identified with $M$ by the transposition $(i thin k)$, the matrices are
$ U_(i k)=U_(k i)=I, quad quad U_(i j)="the action of" (i thin j) "on" M quad (i,j<k). quad quad (4) $

*The Petersen graph.* For $q=1$ the representation $M$ of $S_2$ is the sign, and $U_(12)=-1$, $U_(13)=U_(23)=1$. On vectors with sum zero on two leaves $-1$ is the exchange of the leaves. By Section 2 this is a Moore graph of degree 3.

*The Hoffman–Singleton graph.* Let $q=2$. The group $S_6$ has an outer automorphism $phi$, and $phi$ sends a transposition to a product of three disjoint transpositions. Let $S_6$ act through $phi$ on the 5-dimensional space $W$ of vectors with sum zero in $CC^6$. This representation is irreducible, and a transposition has trace $0-1=-1$. The irreducible representations of $S_6$ of dimension 5 have the diagrams $(5,1)$, $(3,3)$, $(2,2,2)$ and $(2,1,1,1,1)$, and the traces of a transposition are $3,1,-1,-3$. So it is $M$. The matrices (4) are therefore the restrictions to $W$ of the permutation matrices of $phi((i thin j))$ and of the identity. By Section 2 they form a Moore graph of degree 7, and the Hoffman–Singleton graph is the only one @hs. $square$

The construction of this graph from the outer automorphism of $S_6$ is well known @cvl. Theorem 2 shows what it is an instance of. The equation has a solution for every $q$, and for $q=2$ an accident that happens for no other symmetric group turns it into permutations.

#sec[5. Tripling: proof of Theorem 3]
Let $(V_(i j))$ be a unitary Moore graph of degree $kappa=p^2+p+1$ and size $s$. Let $X$ be a set of $3 kappa-2$ points and let $cal(B)$ be a family of subsets of $X$ with $kappa$ elements, called blocks. Three blocks form a _bouquet_ at the point $u$ if they contain $u$ and every other point lies in exactly one of them.

#theorem([Theorem 3′.])[Suppose that for every point $u$ the blocks that contain $u$ can be divided into $m>=1$ bouquets, with the same $m$ for all points. Then there is a unitary Moore graph of degree $9 kappa-6$ and size $3 m s$.]

Theorem 3 follows if $cal(B)$ consists of all subsets with $kappa$ elements. The blocks through $u$ without $u$ are all $(kappa-1)$-subsets of a set with $3(kappa-1)$ elements, and by Baranyai's theorem @bar they can be divided into partitions of this set. So $3m=binom(3 kappa-3, kappa-1)$.

#proof[Number the elements of each block by $1,...,kappa$. Then $V_B (u,v)$ is defined for different points $u,v$ of a block $B$. Let $cal(B)_u$ be the set of the $3m$ blocks that contain $u$, and let $tau_u$ be a permutation of $cal(B)_u$ that permutes the three blocks of each bouquet cyclically. Let $F_u$ be the direct sum of $3m$ copies of $CC^s$, one for each block in $cal(B)_u$. For $c in ZZ_3$ and $u!=v$ let $W_c (u,v): F_v -> F_u$ be the map that for each block $B$ containing $u$ and $v$ sends the summand $tau_v^c (B)$ to the summand $tau_u^c (B)$ by $V_B (u,v)$, and is zero on the other summands.

(a) Let $W_c$ be the block matrix of the maps $W_c (u,v)$ with zero diagonal blocks. If the summand $tau_u^c (B)$ of $F_u$ is renamed $(u,B)$, then $W_c$ becomes the direct sum over all blocks $B$ of copies of the matrix $H$ of $(V_(i j))$ from Section 3. So $W_c$ is Hermitian with eigenvalues $p$ and $-p-1$ only.

(b) Let $u!=v$. Each bouquet at $u$ has exactly one block that contains $v$. Hence the summands $tau_u^c (B)$, $B$ containing $u$ and $v$, $c in ZZ_3$, are all summands of $F_u$, each once, and the same holds for $F_v$. So $W_0 (u,v)$, $W_1 (u,v)$, $W_2 (u,v)$ map three complementary parts of $F_v$ unitarily onto three complementary parts of $F_u$, and $z_0 W_0 (u,v)+z_1 W_1 (u,v)+z_2 W_2 (u,v)$ is unitary for all numbers $z_c$ of modulus 1.

Let $omega=e^(2 pi i\/3)$, $epsilon_0=-1$, $epsilon_1=epsilon_2=1$. The new index set is $X times ZZ_3$, and
$ U_((u,a),(u,b))=-I quad (a!=b), quad quad U_((u,a),(v,b))=sum_(c in ZZ_3) epsilon_c omega^(c(a-b)) W_c (u,v) quad (u!=v). quad quad (5) $
These matrices are unitary by (b), and $U_(j i)=U_(i j)^*$. Let $H$ be their block matrix. For $c in ZZ_3$ and $g in plus.o.big_u F_u$ let $g^((c))$ be the vector with the component $omega^(c a) g_u$ at $(u,a)$. Then $H g^((c))=(alpha_c g+3 epsilon_c W_c g)^((c))$, where $alpha_c$ is minus the sum of $omega^(c d)$ over $d!=0$, that is, $alpha_0=-2$ and $alpha_1=alpha_2=1$. By (a) the eigenvalues of $H$ are $-2-3p$ and $-2+3(p+1)$ for $c=0$, and $1+3p$ and $1-3(p+1)$ for $c!=0$. With $q=3p+1$ these are only $q$ and $-q-1$. So $H^2+H=q(q+1)I$, which is (3) with $k=q^2+q+1=9 kappa-6$.]

For $kappa=7$ take the Hoffman–Singleton graph with $s=5$. There are 19 points, and the size is $5 binom(18,6)=92820$.

#sec[6. Degree 21 in one line: proof of Theorem 4]
The Petersen graph can be written with $V_(i j)=-1$ for all $i!=j$: equation (1) says $-1+(-1)(-1)=0$. So $kappa=3$, $s=1$, and $X$ has seven points. Take the seven lines of the Fano plane as blocks. The three lines through a point form a bouquet, so $m=1$, and Theorem 3′ gives degree 21 and size 3.

In coordinates, let the lines be ${t+1,t+2,t+4}$, $t in ZZ_7$, and number the lines through $u$ by $x in ZZ_3$ so that $x$ stands for $t=u-2^x$, where $2^x$ is 1, 2 or 4. Let $E_(x y)$, $x,y in ZZ_3$, be the matrix units. For $u!=v$ in $ZZ_7$ there is exactly one pair $x!=y$ with $u-v=2^x-2^y$, because the six differences of 1, 2, 4 are all different modulo 7. Then (5) becomes
$ U_((u,a),(u,b))=-I quad (a!=b), quad quad U_((u,a),(v,b))=E_(x,y)-omega^(a-b) E_(x+1,y+1)-omega^(2(a-b)) E_(x+2,y+2). $
Each row of the $63 times 63$ matrix $H$ has 20 non-zero entries, all of them sixth roots of unity, and $H^2+H=20I$. $square$

#sec[7. What this says about degree 57]
At degree 57 the eigenvalues are 7 and $-8$ with relative multiplicities $8\/15$ and $7\/15$. Both $H+8I$ and $7I-H$ are positive semidefinite. Theorems 2 and 3 show that these properties and the identities following from (1) and unitarity at arbitrary size are consistent. A non-existence proof must use some further constraint, such as size 55 or a consequence of the permutation action.

The two objects differ strongly in symmetry. A Moore graph of degree 57 has at most 375 automorphisms @ms, and their number is odd @ish. The solution of Theorem 2 is invariant under all $57!$ permutations of its indices.

*Questions.* (a) By Theorem 1 the size in degree 57 is a multiple of 5. Is there a unitary Moore graph of degree 57 and size 5? This would be 57 subspaces of dimension 5 in $CC^152$, any two of them at the angle with cosine $1\/8$. Is there one of size 55, the size of the graph? (b) Is there one of degree 13 and size 7? (c) Which sizes occur for a given degree?

#sec[8. Checks]
The program `check/unitary.py` uses exact integers and fractions. It verifies the formula of Section 6, the tripling with all 35 triples of seven points (size 15), Lemma 1 for $q<=3$, and the graphs of Petersen and Hoffman–Singleton built from $S_2$ and $S_6$ as in Section 4. The proofs do not depend on it.

#v(4pt)
#bibliography("refs.yml",title:[References],style:"ieee")
