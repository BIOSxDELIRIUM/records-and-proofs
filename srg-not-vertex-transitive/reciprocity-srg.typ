#set document(title: "Open strongly regular graphs that cannot be vertex-transitive", author: "BIOS × Delirium Research Lab")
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
    Open strongly regular graphs that cannot be vertex-transitive #h(1fr) Working paper #h(7pt) / #h(7pt)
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




#label[ALGEBRAIC GRAPH THEORY   /   AUTOMORPHISMS]
#v(6pt)
#text(size:23pt,fill:dark,weight:"semibold")[Open strongly regular graphs that cannot be vertex-transitive]
#v(2pt)
#text(size:13pt,fill:grey)[32 parameter sets, by a closed form of the criterion of Djematene and Kovaľ]
#v(8pt)
Brouwer's table lists 1221 complementary pairs of parameter sets with integral eigenvalues and at most 1300 vertices for which the existence of a strongly regular graph is open. We show that for 32 of them no graph can be vertex-transitive, and that for 66 of them no graph can be a Cayley graph. The tool is not new. An automorphism of odd prime order $p$ gives a lattice over $ZZ$ and a Hermitian lattice over $ZZ[zeta_p]$. Djematene @dj3 and Kovaľ @kaut compared their determinants modulo $1-zeta_p$, and Kovaľ excluded prime orders of automorphisms for eleven parameter sets in this way. We write the resulting condition for an automorphism without fixed vertices in a closed form: if every prime divisor of $d=r-s$, the difference of the two eigenvalues, has odd order modulo $p$, then the divisor $v_theta$ defined in (2) for the eigenvalue $theta$ selected in Theorem 1 is a square modulo $p$. The short proof uses the reciprocity law for the quadratic extension $QQ(zeta_p)\/QQ(zeta_p)^+$.

#sec[1. The condition]
Let $Gamma$ be a strongly regular graph with parameters $(v,k,lambda,mu)$, $v-1>k>mu>0$, whose eigenvalues $k>r>s$ are integers, and let $A$ be its adjacency matrix. Put $d=r-s$. Recall
$ (A-r)(A-s)=mu J, quad quad (k-r)(k-s)=mu v. quad quad (1) $
Let $p$ be an odd prime that does not divide $d$. For $theta in {r,s}$ let $theta'$ be the other eigenvalue and
$ v_theta=product_(q divides k-theta,thick q divides.not p d) q^(v_q (v)), quad quad (2) $
where $q$ runs over primes and $v_q (v)$ is the exponent of $q$ in $v$.

#theorem([Theorem 1 (no fixed vertices).])[Let $sigma$ be an automorphism of $Gamma$ of order $p$ without fixed vertices. Then $p$ divides exactly one of $k-r$, $k-s$. Let $theta$ be the eigenvalue for which $p$ does not divide $k-theta$. Then $p$ divides the multiplicity of $theta$, and exactly $k-theta'$ vertices are adjacent to their images. If every prime divisor of $d$ has odd order modulo $p$, then $v_theta$ is a square modulo $p$.]

Now let $sigma$ have a set $F$ of fixed vertices. Let $A_F$ be the adjacency matrix of the graph induced on $F$, considered over the field $FF_p$, and $J_F$ the all-one matrix. Assume that $p divides.not v$ or $p divides.not k-theta$. By (1) the number $(k-theta')\/v$ is then defined in $FF_p$, and
$ P_F=(theta-theta')^(-1)(A_F-theta' I-(k-theta')/v J_F) quad quad (3) $
is a symmetric matrix over $FF_p$. It is idempotent, as we shall see, so the standard form on $FF_p^F$ is non-degenerate on its image. Let $alpha_theta=1$ if the determinant of this form is a square, and $-1$ if it is not ($alpha_theta=1$ if the image is zero).

#theorem([Theorem 2 (general case).])[Let $sigma$ be an automorphism of $Gamma$ of odd prime order $p divides.not d$, and let $p divides.not v$ or $p divides.not k-theta$. If every prime divisor of $d$ has odd order modulo $p$, then the Legendre symbol of $v_theta$ is $(v_theta \/ p)=alpha_theta$.]

#theorem([Corollary 3.])[(a) Let $p$ divide $v$ and $p^2>v$. If $v_theta$ in Theorem 1 is not a square modulo $p$, and the hypothesis on $d$ holds, then $Gamma$ is not vertex-transitive. (b) If $v_theta$ is not a square for some prime divisor $p$ of $v$ as in Theorem 1, $Gamma$ is not a Cayley graph. (c) Let $mu>=2$ and $p>max(lambda,mu)$. Suppose that there is no integer $h$ with $h=0$ or $lambda+1<=h<k$ such that $h equiv k thick (mod p)$, $n=1+h+h(h-lambda-1)\/mu$ is an integer, $n<v$ and $n equiv v thick (mod p)$. Then an automorphism of order $p$ has no fixed vertices, and Theorem 1 applies to it.]

*Example.* For (115, 18, 1, 3) we have $r=3$, $s=-5$, $d=8$. Let $p=23$. The order of 2 modulo 23 is 11, and 23 divides $k-s$. So $theta=r$, $k-theta=15$ and $v_theta=5$, which is not a square modulo 23. As $18<23$, condition (c) holds, and there is no automorphism of order 23.

*Example.* A Moore graph of degree 57 would have the parameters (3250, 57, 0, 1) and $d=15$. By Mačaj and Širáň @ms an automorphism of prime order has order 3, 5, 7, 11, 13 or 19. Only for $p=11$ do both 3 and 5 have odd order modulo $p$. In this case $F$ is a pentagon @ms. For $theta=-8$ one gets $v_theta=13$, which is not a square modulo 11, and the eigenspace of the pentagon for $-8 equiv 3$ has a determinant which is not a square either. So the condition is satisfied and does not exclude the order 11.

*Earlier work.* Djematene @dj3 proved by this comparison that a graph with the parameters (99, 14, 1, 2) has no automorphism of order 3. Kovaľ @kaut developed it for all odd $p$ that do not divide $d$, with fixed vertices. Theorems 1 and 2 are contained in his formulas (T1), (T2), (T4), (T5), (11)–(15) and the trace identities, using the complement if $p divides k-theta$ and $p divides.not v$. His explicit criterion (Corollary 2.8 with Remark 2.9) is Theorem 1 under the additional assumption that all primes dividing $d n\/gcd(n,k-theta)$, $n=v\/p$, are squares modulo $p$. It gives 55 of the 66 cases below and all 32 cases marked T, but vertex-transitive graphs are not discussed there. We give the divisor formula (2), apply the semiregularity theorem of Marušič @marusic in Corollary 3(a), generalize @kaut[Section 4, equations (17)–(19)] in part (c), and tabulate the exclusions. For symmetric designs a condition of this kind goes back to Hughes @hughes. Congruences for the number of vertices adjacent to their images are in @dkw. Nelson and Swartz @ns apply character theory to Cayley graphs with $v<=1300$; we have not compared our list with theirs.

#sec[2. Proof]
Let $G=chevron.l sigma chevron.r$, $K=QQ(zeta)$ with $zeta=zeta_p$, $O=ZZ[zeta]$, and $K^+$ the real subfield. Let $sigma$ have $a$ fixed vertices and $N$ orbits of length $p$. So $Lambda=ZZ^v$ is the direct sum of $ZZ^a$ and $ZZ[G]^N$. Let $V$ be the eigenspace of $theta$ in $bold(1)^perp$, and $E=(theta-theta')^(-1)(A-theta'-((k-theta')\/v)J)$ the projection to $V$. If $p|v$, then $(k-theta')\/v=mu\/(k-theta)$. So $E$ maps $Lambda_p=ZZ_p^v$ to itself. The lattice $M=E Lambda_p$ is a direct summand of $Lambda_p$, and it is unimodular. We write $S=1+sigma+...+sigma^(p-1)$.

*Step 1. The fixed lattice at the primes $q divides.not p d$.* The lattice $Lambda^G$ has the orthogonal basis of the fixed vertices, of norm 1, and the orbit sums, of norm $p$. It contains $bold(1)$. Let $D$ be the determinant of $Lambda^G inter V$. For a prime $q divides.not p d$ the lattice $Lambda^G times.o ZZ_q$ is unimodular. As $q divides.not d$, the matrix $E$ is integral at $q$ if $q divides.not v$ or $q divides.not k-theta$, and then $q divides.not D$. If $q$ divides $v$ and $k-theta$, it does not divide $k-theta'$; so the projection to the other eigenspace is integral at $q$, its image splits off, and $Lambda^G inter V$ is at $q$ the orthogonal complement of the primitive vector $bold(1)$ of norm $v$ in a unimodular lattice. Its determinant has the $q$-adic valuation $v_q (v)$. Altogether
$ D=p^u v_theta product_(q divides d) q^(a_q) quad quad (4) $
with integers $u,a_q>=0$.

*Step 2. The prime $p$.* By the theorem of Krull and Schmidt the direct summand $M$ of $ZZ_p^a plus.o ZZ_p [G]^N$ is isomorphic to $ZZ_p^(a_1) plus.o ZZ_p [G]^(u_1)$. Consider $M^G\/S M$. It is the image of $E$ on $Lambda^G\/S Lambda$. Since $S$ multiplies fixed vertices by $p$ and maps a vertex of a long orbit to the orbit sum, $Lambda^G\/S Lambda=FF_p^F$, and $A$ and $J$ act there as $A_F$ and $J_F$. So $E$ acts as $P_F$, which is therefore idempotent. The projection of $M$ to $M^G times.o QQ$ is $p^(-1)S$, and as $M$ is unimodular, $p^(-1) S M$ is the dual lattice of $M^G$. Hence the radical of the form on $M^G$ modulo $p$ is $S M$ modulo $p M^G$, and
$ M^G=T perp T' $
with $T$ unimodular of rank $a_1$ and $T'$ divisible by $p$. Modulo $p$ the form on $T$ is the standard form on the image of $P_F$, so the Legendre symbol of $det T$ is $alpha_theta$. The unimodular lattice $T$ splits off from $M$, and $M=T perp M'$ where $M'$ is free over $ZZ_p [G]$ of rank $u_1$, with $T'=S M'$.
The form on $M'$ is described by the Hermitian matrix $C$ over $ZZ_p [G]$ with entries $sum_(g in G) (x_i dot g x_j)g$ for a basis $x_i$. It is invertible because $M'$ is unimodular. Let $c=det C$. Then $S x_i dot S x_j=p epsilon(C_(i j))$ with the augmentation $epsilon$: $ZZ_p [G] -> ZZ_p$. So $det T'=p^(u_1) epsilon(c)$, and by (4) $u=u_1$ and
$ ((v_theta product_(q divides d) q^(a_q))/p)=alpha_theta ((epsilon(c))/p), quad quad (5) $
Under $sigma arrow.r.bar zeta$ the matrix $C$ becomes a Hermitian matrix over $O_p=ZZ_p [zeta]$ whose determinant $c(zeta)$ is a unit of the real subring. Both $epsilon(c)$ and $c(zeta)$ are congruent to the same element of $FF_p=ZZ_p [G]\/(p,sigma-1)=O_p\/(1-zeta)$.

*Step 3. Reciprocity.* The part of $QQ^v$ on which $S$ vanishes is $K^N$ with the standard Hermitian form, where a vertex $sigma^i x$ of an orbit corresponds to $zeta^i$ times the basis vector of this orbit. $A$ acts on it as a Hermitian matrix over $O$, and $J$ acts as 0. Let $X$ be the eigenspace of $theta$ in $K^N$ and $delta in K^+$ the determinant of the form on $X$ in some $K$-basis. It is defined up to norms from $K$ and totally positive. For a place $frak(q)$ of $K^+$ let $(delta)_frak(q)=plus.minus 1$ be the local norm residue symbol for $K\/K^+$. The product over all places is 1, and the real places contribute 1.
If $frak(q)$ lies over a prime $q divides.not p d$, the projection $(theta-theta')^(-1)(A-theta')$ of $K^N$ to $X$ is integral at $frak(q)$. So $delta$ can be taken as a unit at $frak(q)$, and since $K\/K^+$ is unramified there, the symbol is 1.
Let $q divides d$ have odd order modulo $p$. The decomposition group of $q$ in $"Gal"(K\/QQ)=(ZZ\/p)^times$ is generated by $q$ and does not contain $-1$. So the places over $q$ split in $K\/K^+$, and the symbols are 1.
There remains the place over $p$. It is unique and tamely ramified in $K\/K^+$. By Step 2 $delta$ can be taken as $c(zeta)$ there. A unit is a norm in a tamely ramified quadratic extension exactly if its residue is a square. So the symbol at $p$ is the Legendre symbol of $epsilon(c)$.
If all prime divisors of $d$ have odd order modulo $p$, we conclude $(epsilon(c)\/p)=1$. An element of odd order in $FF_p^times$ is a square. So (5) becomes $(v_theta\/p)=alpha_theta$, which is Theorem 2.

*Theorem 1.* Let $F$ be empty. Then $p$ divides $v$, and by (1) and $p divides.not d$ it divides exactly one of $k-r$, $k-s$. With $theta$ as in the theorem $E$ is integral at $p$, $alpha_theta=1$, and $M$ is free over $ZZ_p [G]$. So its rank, the multiplicity of $theta$, is divisible by $p$, and $sigma$ has trace 0 on $V$. Since $sigma$ has trace 0 on $QQ^v$, it has trace $-1$ on the eigenspace of $theta'$, and the trace of $sigma A$, the number of vertices adjacent to their images, is $k-theta'$. $square$

*Corollary 3.* (a) Let $v=p n$ with $n<p$ and let the automorphism group $H$ be transitive. Every orbit of a Sylow $p$-subgroup $P$ has a length divisible by $p$, because $p$ divides $|H:H_x|$ for each vertex $x$; as the lengths are powers of $p$ and at most $v<p^2$, they are equal to $p$. So $P$ acts on each of the $n$ orbits through a group of order $p$, with a kernel of index $p$. A group is not the union of $n<p+1$ subgroups of index $p$. Hence some element of $P$ moves all vertices. Its $p$-th power is trivial on every orbit, and so it has order $p$. (b) In a Cayley graph the elements of order $p$ of the group have no fixed vertices. (c) Let $F$ be non-empty. The common neighbours of two fixed vertices form a set of $lambda$ or $mu$ vertices that is invariant under $sigma$; as $p>lambda,mu$, they are all fixed. Let $B$ be the adjacency matrix of the graph on $F$ and $Delta$ the diagonal matrix of its degrees. Then $B^2=Delta+lambda B+mu(J-I-B)$. Comparing $B dot B^2$ and $B^2 dot B$ we find $(Delta_(x x)-Delta_(y y))(mu-B_(x y))=0$ for $x!=y$. So for $mu>=2$ the graph is regular, of some degree $h$, and counting paths gives $|F|=1+h+h(h-lambda-1)\/mu$. If $h>0$, then $h>=lambda+1$. We have $h equiv k$ and $|F| equiv v$ modulo $p$. If $h=k$, then $F$ is everything because $Gamma$ is connected. $square$

#sec[3. Open parameter sets]
On 1 January 2027 Brouwer's table @btab contains 1221 complementary pairs with $v<=1300$ and integral eigenvalues whose existence is open. We applied Theorem 1 to all of them and to all odd prime divisors $p$ of $v$. It forbids a fixed-point-free automorphism of order $p$ in the following 66 cases.
T: $p^2>v$, so there is no vertex-transitive graph with these parameters. A: by Corollary 3(c) there is no automorphism of order $p$ at all. The other marks refer to earlier results on the order $p$: K for Kovaľ @kaut, who excluded it completely in these nine cases; M for (115, 18, 1, 3), announced by Mačaj in 2014 and proved in @kaut; D for Djematene @dj3.
In all 66 cases there is no Cayley graph. The complementary graphs have the same automorphisms.

#{
  set text(size:8.6pt)
  show table: set text(size:8.6pt)
  table(columns:(1.55fr,0.45fr,0.5fr,1.55fr,0.45fr,0.5fr,1.55fr,0.45fr,0.5fr),inset:(x:4pt,y:2.6pt),
 head([$(v,k,lambda,mu)$],[$p$],[],[$(v,k,lambda,mu)$],[$p$],[],[$(v,k,lambda,mu)$],[$p$],[]),
 [(88, 27, 6, 9)],[11],[TK], [(506, 100, 18, 20)],[23],[TA], [(837, 196, 35, 49)],[31],[T],
 [(99, 14, 1, 2)],[3],[D], [(550, 63, 8, 7)],[11],[], [(856, 95, 6, 11)],[107],[TAK],
 [(115, 18, 1, 3)],[23],[TAM], [(553, 72, 11, 9)],[79],[TA], [(889, 222, 35, 62)],[127],[TAK],
 [(133, 44, 15, 14)],[7],[], [(561, 60, 9, 6)],[11],[], [(924, 142, 20, 22)],[7],[],
 [(217, 88, 39, 33)],[7],[], [(616, 240, 89, 96)],[11],[], [(924, 143, 22, 22)],[7],[],
 [(231, 90, 33, 36)],[11],[], [(637, 60, 11, 5)],[7],[], [(945, 64, 8, 4)],[7],[],
 [(235, 42, 9, 7)],[47],[TAK], [(649, 216, 63, 76)],[59],[T], [(950, 312, 115, 96)],[19],[],
 [(245, 52, 3, 13)],[7],[], [(651, 200, 55, 64)],[31],[T], [(966, 405, 180, 162)],[23],[],
 [(261, 52, 11, 10)],[3],[], [(651, 210, 77, 63)],[31],[T], [(993, 310, 89, 100)],[331],[TAK],
 [(273, 80, 19, 25)],[7],[], [(672, 220, 96, 60)],[7],[], [(1001, 150, 13, 24)],[11],[],
 [(341, 84, 19, 21)],[31],[TA], [(682, 240, 92, 80)],[31],[T], [(1035, 440, 196, 180)],[23],[],
 [(345, 128, 46, 48)],[23],[T], [(705, 256, 80, 100)],[47],[T], [(1045, 234, 53, 52)],[11],[],
 [(364, 33, 2, 3)],[7],[], [(714, 161, 40, 35)],[7],[], [(1045, 324, 123, 90)],[11],[],
 [(364, 121, 48, 36)],[7],[], [(714, 248, 97, 80)],[3],[], [(1085, 256, 48, 64)],[7],[],
 [(372, 56, 10, 8)],[31],[TA], [(715, 228, 65, 76)],[11],[], [(1106, 465, 208, 186)],[79],[T],
 [(381, 114, 29, 36)],[127],[TAK], [(756, 150, 28, 30)],[7],[], [(1135, 216, 45, 40)],[227],[TAK],
 [(385, 60, 5, 10)],[11],[], [(781, 348, 167, 145)],[71],[T], [(1177, 204, 41, 34)],[11],[],
 [(460, 216, 116, 88)],[23],[T], [(813, 252, 71, 81)],[271],[TAK], [(1221, 610, 279, 330)],[3],[],
 [(465, 144, 43, 45)],[31],[T], [(826, 132, 26, 20)],[7],[], [(1222, 481, 180, 195)],[47],[T],
 [(470, 126, 27, 36)],[47],[TA], [(826, 385, 168, 189)],[59],[T], [(1236, 95, 10, 7)],[103],[TA],
 [(474, 165, 52, 60)],[79],[TA], [(826, 405, 208, 189)],[59],[T], [(1288, 234, 80, 34)],[23],[],
 [(497, 240, 127, 105)],[71],[TK], [(837, 76, 15, 6)],[31],[TA], [(1288, 567, 246, 252)],[23],[],
  )
}

For parameter sets marked as existing, 39 pairs of a parameter set and an odd prime $p$ satisfy $p divides v$, $p divides.not d$ and the odd-order condition on the prime divisors of $d$. The square test fails for (209, 100, 45, 50) at $p=11$ and (460, 99, 18, 22) at $p=23$, excluding fixed-point-free automorphisms of these orders. The graphs with 460 vertices that Plummer and Kovaľ have deposited @srg460 have no non-trivial automorphisms at all. In searches with a prescribed group the condition can be checked first.

#sec[4. Checks]
The program #run[check/reciprocity.py] (Python 3, standard library, exact integers, about 20 seconds) tests the condition on graphs that have the automorphism: triangular graphs, square lattice graphs, cyclic Steiner triple systems, the Hoffman–Singleton graph, the symplectic graph on 63 points, lines of PG(3,2) and PG(4,2), and the graph on 77 points from the Witt design. For 71 triples of a graph, an automorphism and an eigenvalue it computes the square class of $D$, the sign $alpha_theta$ and a rational Gram determinant on the part without fixed vectors. Here the prime divisors of $d$ may also have even order; then the products of the symbols over all places above each $q$ are read off from the exponent of $q$ in this determinant. In all cases both sides of the product formula agree. In 16 cases the hypothesis of Theorem 2 holds.

The graphs $T(n)$ and the block graphs of cyclic Steiner triple systems on $n$ points have a fixed-point-free automorphism of order $n$ for prime $n$. For $n<30000$ the hypothesis on $d$ holds in 395 and 250 cases, and $v_theta$ is a square modulo $n$ in all of them. The program also recomputes the table above from the list of open sets in #run[data/open_sets.txt].

#v(4pt)
#text(size:9pt,fill:grey)[The result, the proof and the program were developed with the AI system Claude Opus 5.6 (Anthropic). A reader model of another family checked the proofs. No human referee has read the note yet.]

#v(6pt)
#set text(size:9pt)
#bibliography("refs.yml",title:text(font:sans,size:12.5pt,fill:dark)[References],style:"ieee")
