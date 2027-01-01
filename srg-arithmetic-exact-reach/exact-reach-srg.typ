#set document(title: "The exact reach of arithmetic conditions for strongly regular graphs", author: "BIOS × Delirium Research Lab")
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
    The exact reach of arithmetic conditions #h(1fr) Working paper #h(7pt) / #h(7pt)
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




#label[ALGEBRAIC GRAPH THEORY   /   INTEGRAL LATTICES]
#v(6pt)
#text(size:23pt,fill:dark,weight:"semibold")[The exact reach of arithmetic conditions for strongly regular graphs]
#v(2pt)
#text(size:13pt,fill:grey)[One sign modulo 4, and nothing else]
#v(8pt)
In the autumn of 2026 more than seventy open parameter sets of strongly regular graphs were excluded by the arithmetic of integral lattices @dj @koval @plummer. The conditions used there are necessary. We determine exactly how far they reach. Replace the lattice $ZZ^v$ on which the adjacency matrix acts by an arbitrary positive definite unimodular lattice and keep all identities and parities. We prove that such a lattice exists if and only if one explicit congruence modulo 4 holds (Theorem 1, for multiplicities at least 6 and $v>=17$). The congruence concerns only parameter sets for which $-1$ is a square modulo the difference of the two eigenvalues. In Brouwer's table up to 1300 vertices it fails for 77 complementary pairs, all of them already known to be nonexistent, and it holds for all 1221 pairs with integral eigenvalues that are open today. So for none of these can a contradiction be derived from the identities, the integrality and the parities alone. That includes Conway's graph with 99 vertices. The missing Moore graph of degree 57 is in the same position.

#sec[1. Results]
_Parameters._ Let $v-1>k>mu>0$ and $lambda>=0$ be integers with $k(k-lambda-1)=(v-k-1)mu$ and $v k$ even. We assume that the roots $r>s$ of $x^2-(lambda-mu)x-(k-mu)$ are integers and that the numbers $f,g$ defined by $f+g=v-1$, $k+f r+g s=0$ are positive integers. Put $d=r-s$. We use all the time
$ (k-r)(k-s)=mu v. quad quad (1) $
A strongly regular graph with these parameters has adjacency matrix $A$ with $A bold(1)=k bold(1)$, and on $bold(1)^perp$ the eigenvalues $r$ and $s$ with multiplicities $f$ and $g$.

*Definition.* An _SRG lattice_ for these parameters is a triple $(L,A,j)$ of a positive definite integral unimodular lattice $L$ of rank $v$, a self-adjoint endomorphism $A$ of $L$ and a primitive vector $j in L$ with $j dot j=v$ and $A j=k j$, such that for all $x in L$
$ (A-r)(A-s)x=mu (x dot j) j, quad quad x dot x equiv x dot j, quad x dot A x equiv 0 quad (mod 2), quad quad (2) $
and $r$, $s$ have the multiplicities $f$, $g$ on $j^perp$.

A graph gives the SRG lattice $(ZZ^v,A,bold(1))$: the two congruences hold because $x_i^2 equiv x_i$ and because $A$ has zero diagonal. Conversely, an SRG lattice with $L tilde.equiv ZZ^v$ comes from a graph. Indeed $j$ has odd coordinates by (2), so they are $plus.minus 1$, and we may take $j=bold(1)$. Since $A bold(1)=k bold(1)$, the diagonal of the identity gives $sum_b A_(a b)(A_(a b)-1)=(lambda-mu)A_(a a)$. The sum over $a$ is zero because $"tr" A=0$, and no term on the left is negative. So all $A_(a b)$ are 0 or 1, and the diagonal is zero.

Let $theta in {r,s}$ and let $theta'$ be the other eigenvalue. We write $m_theta$ for the multiplicity of $theta$ and
$ v_theta=product_(q divides k-theta, thick q "odd") q^(v_q (v)) $
for the product of the full powers in $v$ of the odd primes that divide $k-theta$.

#theorem([Theorem 1.])[(a) Suppose that $-1$ is a square modulo $d$. That is, 4 does not divide $d$, and no prime $q equiv 3 thick (mod 4)$ does. Choose $theta$ as follows: $k-theta$ is odd if $d$ is odd; $k-theta equiv 2 thick (mod 4)$ if $d$ and $v$ are even; $theta$ is arbitrary if $d$ is even and $v$ is odd. If an SRG lattice exists, then
$ v_theta equiv m_theta+1-o thick (mod 4), quad quad (3) $
where $o=v\/2$ if $d$ and $v$ are even and $theta' equiv 1,2 thick (mod 4)$, and $o=0$ otherwise.
(b) Let $f,g>=6$ and $v>=17$. If $-1$ is not a square modulo $d$, or if (3) holds, then an SRG lattice exists.]

Such a $theta$ always exists: if $d$ is odd, one of $k-r$, $k-s$ is odd, and if $d equiv 2 thick (mod 4)$ and $v$ is even, then by (1) both are even and they differ by 2 modulo 4. For $v$ odd and $d$ even the two choices of $theta$ give equivalent conditions.

Any two SRG lattices $L$ with the same $v$ are in the same genus, that of $ZZ^v$. The pair $(L,j)$ cannot be distinguished from $(ZZ^v,bold(1))$ over any $ZZ_p$ either, by @moore[Lemma 3]. So Theorem 1 says: _the arithmetic of the identities (2) has exactly one consequence, the sign in (3)._ To go further one has to use that $L$ is $ZZ^v$ itself, for instance through short vectors and theta series, or identities of higher degree such as those at equality in the Krein condition @plummer.

#table(columns:(auto,auto,auto,auto,auto,1fr),
 head([parameters],[$d$],[$theta$, $m_theta$],[$v_theta$],[$m_theta+1-o$],[]),
 [(96, 35, 10, 14)],[10],[$-7$, 32],[3],[33],[fails: no graph @koval],
 [(176, 25, 0, 4)],[10],[3, 120],[11],[$121-88$],[fails: no graph @koval],
 [(169, 42, 5, 12)],[13],[3, 126],[169],[127],[fails: no graph @dj @koval],
 [(100, 22, 0, 6)],[10],[$-8$, 22],[25],[$23-50$],[holds: Higman–Sims graph],
 [(99, 14, 1, 2)],[7],[],[],[],[no condition; the graph is open],
 [(3250, 57, 0, 1)],[15],[],[],[],[no condition; the graph is open])

*Brouwer's table.* On 1 January 2027 the table @btab contains 2124 complementary pairs with integral eigenvalues and $v<=1300$: 632 exist, 271 do not, 1221 are open. Condition (3) fails for 77 pairs. All of them are marked as nonexistent. It holds for the other pairs, and in the 1221 open cases both multiplicities are at least 6. So every open pair has an SRG lattice. In particular the 14 open pairs that were left undecided in @koval[Section 8] cannot be excluded by the condition given there, in any representation (see Section 5).

*Earlier work.* For odd $d$ the necessity of (3) was found by Obata @obata and independently by Djematene @dj. Kovaľ @koval gave a condition in terms of finite quadratic modules and excluded 70 open pairs by computer. Plummer @plummer[Proposition 4.4] found a closed form of the necessary condition by means of characteristic vectors, for all $d$, and noted that it excludes the same 77 pairs. So part (a) is not new in substance. We give a proof because it is short and because its local form is used in part (b). Part (b) is new to our knowledge. For the Moore graph an SRG lattice was constructed in @moore. Bagchi @bagchi studied the determinants and Hasse invariants of the eigenspaces as invariants of a graph.

#sec[2. The condition is necessary]
Let $(L,A,j)$ be an SRG lattice. For a prime $p$ write $L_p=L times.o ZZ_p$. Let $V_theta$ be the eigenspace of $theta$ in $j^perp times.o QQ$ and $M_theta=L inter V_theta$. Because $L$ is unimodular and $M_theta$ is primitive, the projection of $L$ to $V_theta$ is the dual lattice $M_theta^*$. For $x in L$ with projection $x_theta$ and $t=x dot j$
$ (A-theta')x=(theta-theta')x_theta+(k-theta')/v thick t thick j. quad quad (4) $

*Odd primes.* Let $p$ be odd and $p divides.not d$. If $p divides.not v$, then (4) shows $M_theta^*=M_theta$ over $ZZ_p$. If $p divides v$, then by (1) $p$ divides exactly one of $k-r$, $k-s$. If this is $k-theta'$, then $(k-theta')\/v=mu\/(k-theta)$ is in $ZZ_p$, and again $M_theta$ is unimodular at $p$. If it is $k-theta$, then $M_(theta')$ is unimodular at $p$, it splits off from $L_p$, and $M_theta$ is the orthogonal complement of the primitive vector $j$ in a unimodular lattice; so $p$ divides $det M_theta$ with the exponent $v_p (v)$. Hence
$ det M_theta=2^a b product_(q divides k-theta, thick q divides.not 2 d) q^(v_q (v)), quad quad (5) $
where all primes dividing $b$ are odd divisors of $d$. If $-1$ is a square modulo $d$, the odd part of $det M_theta$ is therefore congruent to $v_theta$ modulo 4.

*The prime 2.* We show that the odd part of $det M_theta$ is congruent to $m_theta+1-o$ modulo 4, if $4 divides.not d$ and $theta$ is chosen as in Theorem 1. All lattices are now over $ZZ_2$. By (2) the lattice $M_theta subset j^perp$ is even. An even unimodular lattice of rank $n$ is an orthogonal sum of planes with determinants $equiv -1 thick (mod 4)$. So $n$ is even and its determinant is congruent to $(-1)^(n\/2)equiv n+1$.

Let $d$ be odd. Then $k-theta$ is odd, $(k-theta')\/v=mu\/(k-theta)$ is in $ZZ_2$, and $M_theta$ is unimodular by (4). This gives the claim with $o=0$.

Let $d equiv 2 thick (mod 4)$. Then $tau=(k-theta')\/v$ is in $ZZ_2$. This is clear if $v$ is odd. If $v$ is even, $k equiv theta' equiv theta+2 thick (mod 4)$, so $mu=k+r s equiv theta'(theta'+3)$ modulo 4 is even, and $tau=mu\/(k-theta)$ with $k-theta equiv 2 thick (mod 4)$. By (4) $2M_theta^* subset M_theta$, that is $M_theta=U_0 perp 2U_1$ with unimodular $U_0$, $U_1$, and $U_0$ is even. From $x dot A x=theta x_theta dot x_theta+theta' x_(theta') dot x_(theta')+k t^2\/v$ and $x dot x=x_theta dot x_theta+x_(theta') dot x_(theta')+t^2\/v$ we get
$ (theta-theta') x_theta dot x_theta=x dot A x-theta' x dot x-tau t^2 equiv (theta'+tau) t thick (mod 2). quad quad (6) $
If $theta'+tau$ is even, all $x_theta dot x_theta$ are in $ZZ_2$. The projection is $U_0 perp 1/2 U_1$, so $U_1$ is even as well, $m_theta$ is even, and the odd part of $det M_theta$ is $equiv (-1)^(m_theta \/2)$: the claim with $o=0$. For odd $v$ this is the case, because $k$ is even and $tau equiv k-theta'$. For even $v$ we have $tau equiv mu\/2 thick (mod 2)$, and $mu equiv 0,0,2,2$ modulo 4 for $theta' equiv 0,1,2,3$; so $theta'+tau$ is even exactly for $theta' equiv 0,3$.

Let $theta'+tau$ be odd. Then $x_theta dot x_theta equiv t\/2 thick (mod 1)$ by (6). Let $c in U_1$ be a characteristic vector, $a dot a equiv a dot c thick (mod 2)$ for $a in U_1$ (products in $U_1$), and let $z in 2U_1 subset M_theta$ be the corresponding element of $M_theta$. If $x_theta=u+a\/2$ with $u in U_0$, $a in U_1$, then $t equiv 2 x_theta dot x_theta equiv a dot a equiv a dot c=x dot z$ modulo 2. So $x dot (z-j)$ is even for all $x in L_2$, hence $z=j+2y$ with $y in L_2$, and
$ 2 (c dot c)=z dot z=v+4(j dot y+y dot y) equiv v thick (mod 8). $
Thus $c dot c equiv v\/2 thick (mod 4)$. Since $U_1$ is odd, it is diagonal, $U_1=chevron.l a_1,...,a_n chevron.r$, and $c dot c equiv sum a_i equiv n+1-product a_i thick (mod 4)$. So $n equiv v\/2 thick (mod 2)$, $det U_1 equiv n+1-v\/2$, and the odd part of $det M_theta$ is congruent to $(-1)^((m_theta-n)\/2)(n+1-v\/2) equiv m_theta+1-v\/2$, because $-y equiv y+2 thick (mod 4)$ for odd $y$. $square$

#sec[3. Local lattices]
For part (b) we write down SRG lattices over $ZZ_p$. They are orthogonal sums of a _core_, which contains $j$, and of blocks on which $x dot j=0$. In each case one checks (2), self-adjointness and unimodularity on a basis; the program does this too.

*Blocks.* Let $Q$ be a unimodular lattice over $ZZ_p$, even if $p=2$. The first kind of block is $Q$ itself with $A=r$ or $A=s$. The second kind is _glued_: for $i>=1$ with $p^i divides d$ take $p^i Q$ with $A=theta$, $-p^i Q$ with $A=theta'$, and add the vectors $p^(-i)(x,x)$ for $x in Q$. The result is unimodular. For $p=2$ all its norms are even, and $x dot A x$ is even if $Q$ is even or $2^(i+1) divides d$. In the last case $Q$ may be odd.

#theorem([Lemma 2 (cores).])[For every prime $p$ there is a core of rank at most 4. Its eigenspaces for $theta$ and $theta'$ in $j^perp$ have rank at most 2.]
#proof[If $p divides.not v$, take $ZZ_p j$. For $p=2$ we need that $j dot A j=k v$ is even, and it is. Let $p divides v$. Put $w=v_p (v)$, $n=v_p (mu)$, $alpha_theta=v_p (k-theta)$; by (1) $alpha_r+alpha_s=w+n$. Let $a=0$ if $p$ is odd and $a=1$ if $p=2$.

_Core_ $P_2(theta)$. If $tau=(k-theta)\/v in ZZ_p$, take the basis $j,y$ with $y dot j=1$, $y dot y=a$ and $A y=theta y+tau j$. For $p=2$ we need that $y dot A y=theta+tau$ is even.

_Core_ $P_4$. Let $n<min(alpha_r,alpha_s,w)$. Take $j$, $y$, $A y$ with $y dot j=1$, $y dot y=a$, $y dot A y=0$; all other products follow from (2). For $p=2$ we use this core only if $d$ is even; then $lambda$ and $mu$ are even, $A y dot A y=k=A y dot j$, and $A y dot A^2 y=lambda k$ is even. Let $z$ be the component of $A y$ orthogonal to $j$ and $y$. Then $z dot z=mu$ for $a=0$ and $z dot z=k(v-k-1)\/(v-1)$ for $a=1$, and in both cases $v_p (z dot z)=n$, because modulo $p^(n+1)$ we have $v equiv 0$ and $k equiv r equiv s$, so that $k(k+1) equiv k+r s=mu$. If $n=0$ (only for $p$ odd), the lattice spanned by $j,y,A y$ is unimodular. If $n>0$, add a vector $zeta$ orthogonal to these with $zeta dot zeta=-z dot z$, $A zeta=theta zeta$ for one of the eigenvalues, and $w_0=p^(-n)(z+zeta)$. One finds $A z=(r+s-c)z+(z dot z)(1-v a)^(-1)(j-v y)$ with $c=k\/(1-v a) equiv k equiv theta'$ modulo $p^(n+1)$. Hence $A w_0-theta w_0$ is in the lattice and $w_0 dot w_0=w_0 dot j=0$, and for $p=2$ the number $w_0 dot A w_0=2^(-2n)(r+s-c-theta)(z dot z)$ is even.

_Core_ $P_5(theta)$, for $p=2$. Let $e=v_2(d)=alpha_theta$, $w>e$, $tau=(k-theta')\/v in ZZ_2$, and let $theta'+tau$ be odd. Take $j,y,xi$ with $y dot j=1$, $y dot y=1$, $j dot xi=0$, $y dot xi=1$, $xi dot xi=2^e$ and
$ A xi=theta xi, quad A y=theta' y+(theta-theta')/2^e xi+tau j. $
Here $y dot A y=theta'+(theta-theta')\/2^e+tau$ is even. The component $z$ of $j$ orthogonal to $y$ and $xi$ has norm $z dot z=v-2^e\/(2^e-1)=2^e u$ with $u$ odd. Add $xi'$ orthogonal to these with $xi' dot xi'=2^e (2^e-1)u$, $A xi'=theta xi'$, and $w_0=2^(-e)(z+xi')$. Then $w_0 dot w_0=w_0 dot j=u$. The vector $A w_0-theta w_0=2^(-e)((k-theta)j+c_1 (A-theta)y)$ with $c_1=-2^e\/(2^e-1)$ is in the lattice, and $w_0 dot A w_0 equiv theta+1+tau equiv 0 thick (mod 2)$.

_These cores suffice._ From $k+f r+g s=0$ we get
$ (theta-theta') m_theta=-(k-theta')-theta' v. quad quad (7) $
Let first $p divides.not d$. One of the $alpha_theta$ is 0 and the other is at least $w$, and $P_2$ works for the other one. If $p=2$, then $tau equiv mu equiv theta$ modulo 2, because $mu=k+r s$, $k equiv theta$ and $theta' equiv theta+1$.
Let $p divides d$ be odd. If $alpha_r>=w$ or $alpha_s>=w$, use $P_2$. Otherwise $n=alpha_r+alpha_s-w<min(alpha_r,alpha_s,w)$, and $P_4$ works.
Let $p=2$ and $e=v_2(d)>=1$. Then $k equiv r equiv s$ and $mu$, $lambda$ are even. If $alpha_r=alpha_s<e$, then (7) gives $v_2(r v)=alpha_r$. So $tau=(k-r)\/v$ is in $ZZ_2$ with $v_2(tau)=v_2(r)$, $r+tau$ is even, and $P_2(r)$ works. Otherwise one of the two exponents is $e$ and the other is larger; let $alpha_theta=e<alpha_(theta')$. If $alpha_(theta')<w$, then $n<e$ and $P_4$ works. If $alpha_(theta')>=w$, then $tau=(k-theta')\/v in ZZ_2$. If $theta'+tau$ is even, $P_2(theta')$ works. If it is odd and $w>e$, $P_5(theta)$ works. There remains $theta'+tau$ odd and $w<=e$. By (7) $2^e$ divides $theta' v$. If $theta'$ were even, $tau$ would be odd and $alpha_(theta')=w<=e$, a contradiction. So $theta'$ and $theta$ are odd, $w=e=alpha_theta$, and $P_2(theta)$ works.]

#sec[4. Gluing: the condition is sufficient]
Let $f,g>=6$ and $v>=17$. Let $theta$ be as in Theorem 1 if $4 divides.not d$, and the eigenvalue with the smaller multiplicity if $4 divides d$. We describe $V_theta times.o QQ_p$ by its determinant modulo squares and its Hasse invariant.

#theorem([Lemma 3.])[Over $ZZ_p$ there are SRG lattices with the following invariants of $V_theta$.
#v(2pt)
(A) $p$ odd, $p divides d$: every determinant and both Hasse invariants.
#v(1pt)
(B) $p$ odd, $p divides.not d$: every determinant whose $p$-adic valuation is $v_p (v)$ if $p divides k-theta$, and 0 otherwise.
#v(1pt)
(C) $p=2$, $4 divides d$: for every unit $u$ there is $x in {0,1}$ such that $2^x u$ occurs with both Hasse invariants.
#v(1pt)
(D) $p=2$, $4 divides.not d$: there is $x in {0,1}$ such that $2^x u$ occurs for all units $u equiv m_theta+1-o thick (mod 4)$.]
#proof[In all cases we take a core and add blocks. The determinant of the whole lattice has to be a square. For this we keep one block $Q$ with $A=theta'$ and $Q$ unimodular of rank 1 ($p$ odd) or 2 ($p=2$) and change its determinant; for $p=2$ the determinant of the whole is automatically $equiv 1$ modulo 4, because $j$ is a characteristic vector of norm $v$, and the two even planes $H=(0 thick 1; 1 thick 0)$ and $E=(2 thick 1; 1 thick 2)$ have determinants $-1$ and 3, which differ by the factor $-3 equiv 5$ modulo 8.

(A) The core takes at most 2 dimensions of $V_theta$, so there is room for a form of rank at least 3. Such forms over $QQ_p$ have arbitrary invariants, and each of them is $chevron.l "units" chevron.r perp p chevron.l "units" chevron.r$ with at most two terms of the second kind. We realize the first part by blocks with $A=theta$ and the second by glued blocks with $i=1$. On the side of $theta'$ this needs at most $2+2+1$ dimensions. (B) The blocks are unimodular, and the core contributes $v_p (v)$ exactly if it is $P_2(theta)$.

(C) On the side of $theta$ use glued blocks with $i=1$ and $Q=chevron.l epsilon chevron.r$, one or two of them according to parity, an even plane $T$, and planes $H$. For $T$ take $E$ with $A=theta$, or the glued block with $i=1$ and $Q=E$, which contributes $2E$. The units $epsilon$ give every class of units. $E$ and $2E$ have the same determinant and different Hasse invariants, as $(2,6)_2=-1$ and $(1,3)_2=1$. This needs at most $2+2+2$ dimensions for $theta$, and $2+2+2+2$ for $theta'$, whose multiplicity is at least $(v-1)\/2>=8$.

(D) The core at 2 takes at most 2 dimensions of each eigenspace, and the rest is filled with planes $H$. Replacing one plane $H$ with $A=theta$ by $E$ multiplies the determinant by 5. By Section 2, which only used the lattice over $ZZ_2$, the odd part of the determinant is $equiv m_theta+1-o$ modulo 4. So both classes of such units occur. It remains to see that the core leaves an even number of dimensions of $V_theta$; the same is then true for $V_(theta')$, because the rank of the core is odd exactly if $v$ is odd. By (7) $d m_theta equiv (k-theta')+theta' v$ modulo 2 if $d$ is odd, and $m_theta equiv ((k-theta')+theta' v)\/2$ modulo 2 if $d equiv 2 thick (mod 4)$.
If $d$ is odd, $k-theta'$ is even, and $theta' v$ is even as well, since $k$ is even for odd $v$. So $m_theta$ is even, and the core $ZZ_2 j$ or $P_2(theta')$ takes nothing from $V_theta$.
If $d equiv 2$ and $v$ is even, then $4 divides k-theta'$ and $m_theta equiv theta' v\/2$. The core $P_2(theta)$ takes one dimension, and it is used for odd $theta'$ and $w=1$, when $m_theta$ is odd. The other cores take 0 or 2. Then $m_theta$ is even: this is clear if $theta'$ is even or $w>1$, and for $w=1$ and $theta'$ odd we have $theta' equiv 1 thick (mod 4)$, since $theta' equiv 3$ gives $mu equiv 2$ modulo 4 and by (1) $alpha_(theta')=w+1-alpha_theta=1$, which contradicts $4 divides k-theta'$.
If $d equiv 2$ and $v$ is odd, $k$ is even, the core is $ZZ_2 j$, and we need $k+theta'(v-1) equiv 0 thick (mod 4)$. By (1) and $mu=k+r s$ we have $k(k-r-s-v)=r s(v-1)$, where the second factor is odd. If $r,s$ are even, 8 divides $r s$ and hence $k$. If they are odd, $r s equiv -1$ and $r+s equiv 0$ modulo 4, so $k equiv v-1$ modulo 4, and $k+theta'(v-1) equiv (v-1)(1+theta')equiv 0$.]

*Proof of Theorem 1 (b).* Let $D_0=product q^(v_q (v))$ over the primes $q divides k-theta$ with $q divides.not 2d$. We look for a positive integer $D=2^x D_0 b$, where $b$ is 1 or a prime divisor of $d$, such that $D$ is allowed by Lemma 3 at every prime. If $4 divides d$, take $b=1$ and $x$ from (C). Let $4 divides.not d$. If a prime $q equiv 3 thick (mod 4)$ divides $d$, one of $b=1$ and $b=q$ satisfies the condition modulo 4 in (D). If $-1$ is a square modulo $d$, then $D_0 equiv v_theta thick (mod 4)$, and (3) is the condition in (D) for $b=1$.

Choose lattices $L_p$ from Lemma 3 with $det V_theta=D$ for all $p divides 2 d v$. There is a prime $p_0$ where the Hasse invariant is free: 2 if $4 divides d$, and otherwise an odd prime divisor of $d$. (Here $d>=3$, since $d=1$ gives $mu=k$ and $d=2$ gives $mu=k$ or $k=v-1$.) With its help the product of all Hasse invariants becomes 1. Then there is a positive definite rational quadratic space $V_theta$ of dimension $m_theta$ with determinant $D$ and these local invariants @serre[Ch. IV, 3.3]. The other eigenspace is determined locally by $chevron.l v chevron.r perp V_theta perp V_(theta')=chevron.l 1,...,1 chevron.r$, its invariants satisfy the product formula as well, and we get $V_(theta')$. On $V=QQ j perp V_theta perp V_(theta')$ let $A$ act by $k$, $theta$, $theta'$. Each $L_p$ is a lattice in $V times.o QQ_p$. For the primes not dividing $2 d v$ we take the localizations of a fixed $A$-stable lattice that contains $j$, and at the finitely many of them where it is not unimodular or $j$ is not primitive a sum of blocks and $ZZ_p j$ as above. Then $L={x in V: x in L_p "for all" p}$ is a lattice with these localizations. It is unimodular, contains $j$ as a primitive vector and is stable under $A$; the conditions (2) hold because they hold at every prime. $square$

#sec[5. What the theorem says about other conditions]
Let $G=b(A-rho)+c J$ be an integral representation of a graph as in @koval, with $rho in {r,s}$, positive semidefinite and with even diagonal entry $nu=c-b rho$. For an SRG lattice put $[x,y]=b (x dot A y)-b rho (x dot y)+c (x dot j)(y dot j)$. By (2) $[x,x] equiv nu thick (x dot j) equiv 0$ modulo 2. So $L$ modulo the kernel of this form is an even lattice with the Gram matrix $G$ replaced by $[thin,thin]$, and the proof of @koval[Theorem 3.1] for positive row sum and of @koval[Proposition 3.4] for zero row sum goes through, with $x dot x$ and $x dot j$ in place of $sum z_i^2$ and $sum z_i$. The same holds for determinants, discriminant groups and Hasse invariants of eigenspaces and for characteristic vectors in the second-moment test of @plummer. So none of these conditions can exclude a parameter set that satisfies the hypotheses of Theorem 1 (b). This is a statement about a method. It does not say that the graphs exist.

Two kinds of arguments are not covered: those that use short vectors of $ZZ^v$ or theta series, which have excluded several further sets, and identities of degree 3 and 4 in the coordinates, for instance at Krein equality @plummer. For small multiplicities ($f$ or $g$ below 6) we do not claim anything; in the table all such sets are decided.

#sec[6. Checks]
The program #run[check/exact_reach.py] (Python 3, standard library, exact arithmetic, about one minute) evaluates (3) for all 2124 pairs and their complements. For each of the 1221 open pairs and for (3250, 57, 0, 1) it follows Sections 3 and 4: it chooses $D$, writes every core and block at every prime dividing $2 d v$ as an explicit Gram matrix with the matrix of $A$, checks (2), self-adjointness and unimodularity at $p$, computes the local invariants, checks that the whole space is a sum of $v$ squares, and checks the product formula. All five kinds of cores occur. For the first twelve sets that fail (3) the same search finds no solution. The table was read on 1 January 2027; the file #run[data/brouwer_integral.txt] contains the 2124 pairs with their status.

#v(4pt)
#text(size:9pt,fill:grey)[The result, the proof and the program were developed with the AI system Claude Opus 5.6 (Anthropic). A reader model of another family checked the proofs. No human referee has read the note yet.]

#v(6pt)
#set text(size:9pt)
#bibliography("refs.yml",title:text(font:sans,size:12.5pt,fill:dark)[References],style:"ieee")
