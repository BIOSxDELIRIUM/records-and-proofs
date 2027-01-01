#set document(title: "Prime symmetries that arithmetic cannot exclude", author: "BIOS × Delirium Research Lab")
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
    Prime symmetries that arithmetic cannot exclude #h(1fr) Working paper #h(7pt) / #h(7pt)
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
#text(size:24pt,fill:dark,weight:"semibold")[Prime symmetries that arithmetic cannot exclude]
#v(2pt)
#text(size:13pt,fill:grey)[Strongly regular graphs with an automorphism of prime order, and the missing Moore graph]
#v(8pt)
If a Moore graph of degree 57 exists, its automorphisms of prime order can only have order 3, 5, 7, 11, 13 or 19 @ms @inv. No contradiction is known for any of these orders. For each of the six primes we construct a positive definite unimodular lattice of rank 3250 with an operator that satisfies the matrix identity and both parity conditions in (1), and with an automorphism of this order that has the traces listed in Theorem 2 and is at every prime the same as a permutation of the vertices would be; for the order 5 we treat only free actions. So these lattice axioms and trace data, and everything that follows from them by determinants, discriminant groups, Hasse invariants and reciprocity laws, cannot rule out any of the six orders. In general, let $p$ be an odd prime that divides the number $v$ of vertices of a strongly regular graph but not the difference of its eigenvalues. We prove that, if an SRG lattice exists and under bounds on the multiplicities, the criterion of Djematene and Kovaľ in the form of @vt is necessary and sufficient for an SRG lattice with a free symmetry of order $p$ (Theorem 1).

#sec[1. Results]
We use the notation of @reach. Let $(v,k,lambda,mu)$ be parameters with $v-1>k>mu>0$, $v k$ even, integral eigenvalues $r>s$ and multiplicities $f,g$. Put $d=r-s$. An _SRG lattice_ $(L,A,j)$ consists of a positive definite unimodular lattice $L$ of rank $v$, a self-adjoint endomorphism $A$ and a primitive vector $j$ with $j dot j=v$, $A j=k j$ and
$ (A-r)(A-s)x=mu(x dot j)j, quad x dot x equiv x dot j, quad x dot A x equiv 0 quad (mod 2), quad quad (1) $
where $r,s$ have the multiplicities $f,g$ on $j^perp$. A graph is the same as an SRG lattice with $L=ZZ^v$. We recall $(k-r)(k-s)=mu v$.

*Definition.* Let $G$ be a group of prime order $p>2$ with generator $sigma$, and $v=a+p N$. An SRG lattice _with a symmetry of order $p$ and $a$ fixed points_ is an SRG lattice with an isometry $sigma$ of $L$ of order $p$ such that $sigma A=A sigma$, $sigma j=j$, and such that for every prime $ell$ there is an isometry of $L times.o ZZ_ell$ with $ZZ_ell^a plus.o ZZ_ell [G]^N$ (with the standard form) that commutes with $sigma$ and maps $j$ to $(1,...,1)$.

An automorphism of a graph with $a$ fixed vertices gives such a symmetry of $ZZ^v$.

#theorem([Theorem 1.])[Let $p$ be an odd prime with $p divides v$ and $p divides.not d$. Then $p$ divides exactly one of $k-r,k-s$. Let $theta$ be the eigenvalue with $p divides.not k-theta$, $n=v\/p$ and $u=m_theta \/p$, where $m_theta$ is the multiplicity of $theta$. Suppose $n>=17$, $u>=6$, $n-1-u>=6$, and that there is an SRG lattice for $(v,k,lambda,mu)$ (that is, the condition of @reach[Theorem 1] holds). An SRG lattice with a symmetry of order $p$ without fixed points exists if and only if
#v(2pt)
(a) some prime divisor of $d$ has even order modulo $p$, or
#v(1pt)
(b) $v_theta=product q^(v_q (v))$, over the primes $q$ that divide $k-theta$ and not $d$, is a square modulo $p$.]

Djematene @dj3 introduced the comparison behind (b) for the Conway parameters at $p=3$, Kovaľ @kaut generalized it to odd primes that do not divide $d$, and @vt gives the necessary condition in this form. New is the existence. The pairs of open parameter sets and primes that are excluded in @vt by (b) are therefore all that can be excluded in this way, as far as the bounds of the theorem are satisfied.

#theorem([Theorem 2.])[Let $(v,k,lambda,mu)=(3250,57,0,1)$. For each row of the following table there is an SRG lattice with a symmetry $sigma$ of order $p$ and $a$ fixed points for which $"tr"(sigma A)=b$.]

#table(columns:(auto,auto,auto,1fr,1fr),
 head([$p$],[$a$],[$b$],[$t_7, thick u_7$],[$t_(-8), thick u_(-8)$]),
 [3],[10],[0],[577, 576],[512, 504],
 [5],[0],[$50+75c$, $0<=c<=6$],[$345+4c$, $346-c$],[$304-4c$, $304+c$],
 [7],[$2+7c$, $0<=c<=5$],[$49(c+1)$],[$247+6c$, $247-c$],[218, 217],
 [11],[5],[55],[159, 157],[140, 138],
 [13],[0],[65],[133, 133],[116, 117],
 [19],[1],[57],[91, 91],[80, 80])

Here $t_theta$ and $u_theta$ are the multiplicities of the trivial and of each non-trivial character of $G$ in the eigenspace of $theta$. They follow from $"tr" sigma=a$ and $"tr" sigma A=b$. In a graph $a$ is the number of fixed vertices and $b$ the number of vertices adjacent to their images. By Mačaj and Širáň @ms the possible fixed graphs are the Petersen graph ($p=3$); nothing, a pentagon or a Hoffman–Singleton graph ($p=5$); a star with $2+7c$ vertices ($p=7$); a pentagon ($p=11$); nothing ($p=13$); one vertex ($p=19$). The bounds and traces for the order 7 are due to Kováčiková, as recovered in @inv[Theorem 1.2], which also gives the exact traces for 11, 13 and 19. For $p=5$ we treat only the case without fixed vertices. In the lattices that we construct for $p=7,11,19$ the operator $A$ acts on $L^G\/(1+sigma+...+sigma^(p-1))L tilde.equiv FF_p^a$ with the eigenvalues and quadratic characters of the adjacency matrix of the fixed graph.

*What this means.* The stated lattice axioms and trace data alone cannot rule out any of the six prime orders. A graph would additionally require the standard integral lattice. To exclude a symmetry one has to use that $L$ is $ZZ^(3250)$ with its basis, for instance that all entries of the matrix are non-negative. The theorems do not say that a graph or an automorphism exists. Mačaj and Širáň showed that the group of automorphisms of the graph has at most 375 elements. The case without symmetry is treated in @moore and @reach.

#sec[2. The fixed part]
Let $(L,A,j,sigma)$ be an SRG lattice with a symmetry of order $p$. Put $S=1+sigma+...+sigma^(p-1)$, $L^G$ for the fixed lattice and $L'=ker S$. At a prime $ell!=p$ we have $L_ell=L^G_ell perp L'_ell$.

*No fixed points.* Then $L^G_ell$ is for every $ell$, including $p$, isometric to $chevron.l p chevron.r^n$. Let $E$ be the lattice $L^G$ with the form $(x,y)=(x dot y)\/p$. It is positive definite and unimodular of rank $n=v\/p$, $(j,j)=n$, $j$ is primitive, and $B=A|_E$ satisfies
$ (B-r)(B-s)x=p mu (x,j)j, quad (x,x) equiv (x,j), quad (x,B x) equiv 0 quad (mod 2). $
On $V_theta$ all $p$-th roots of unity occur equally often, because $sigma$ has trace 0 there (see @vt). So $theta$ has the multiplicity $u=m_theta\/p$ in $E$, and $theta'$ has the multiplicity $n-1-u$. Thus $E$ looks like an SRG lattice with $n$ and $p mu$ in place of $v$ and $mu$.

#theorem([Lemma 3.])[Sections 2, 3 and 4 of @reach hold for such lattices $E$, with $n$, $p mu$, $u$, $n-1-u$ in place of $v$, $mu$, $m_theta$, $m_(theta')$, and the condition for the existence of $E$ is equivalent to that for $L$. In addition, the class of $det (E inter V_theta)$ at $p$ can be prescribed as the class of any positive integer $D=2^x b product_(q divides k-theta, thick q divides.not 2d) q^(v_q (v))$ for which the determinant class on the side chosen in @reach[Section 4] is supplied by @reach[Lemma 3 (C) or (D)] at 2, where $b$ is a product of different odd prime divisors of $d$.]
#proof[These sections use three relations between the parameters: $(k-r)(k-s)=mu v$; $mu=k+r s$; and $(theta-theta')m_theta=-(k-theta')-theta' v$. The first becomes $(k-r)(k-s)=(p mu)n$. The third, divided by $p$, reads $(theta-theta')u=-(k-theta')\/p-theta' n$. At a prime $ell!=p$ the factors $p$ and $1\/p$ are odd units, and nothing changes in valuations and parities. We use $mu=k+r s$ for the original parameters. For $E$ the number corresponding to $tau$ is $p$ times the original $tau$ and has the same parity. If $n$ is odd and $d equiv 2 thick (mod 4)$, the numerator in the parity calculation of @reach[Section 4] is divided by the odd unit $p$, which preserves divisibility by 4. In the core $P_4$ the norm $A y dot A y=(k-mu)a+mu$ becomes $(k-mu)a+p mu$, which differs from the old value by $(p-1)mu in 2mu ZZ$; its parity and the valuation of $z dot z$ are as before.
At $ell=p$ we have $p divides.not d$, $p$ divides $k-theta'$ with exponent $v_p (p mu n)>=v_p (n)$, and the core $P_2(theta')$ or $ZZ_p j$ works. So $E inter V_theta$ is unimodular at $p$.

_The two conditions agree._ Let $-1$ be a square modulo $d$, and let $eta in {r,s}$ be the eigenvalue chosen in @reach[Theorem 1 (a)]; it may be $theta$ or $theta'$. Let $W(h)$ be the product of the full powers in $h$ of the odd primes that divide $k-eta$, and let $m$ be the multiplicity of $eta$ in $E$. The condition for $E$ is $W(n) equiv m+1-o_E thick (mod 4)$ with $o_E$ defined as in @reach, and for $L$ it is $W(v) equiv m_eta+1-p o_E$. If $eta=theta$, then $W(v)=W(n)$, $m_eta=p m$, and the right sides differ by $(p-1)(m-o_E)$, which is divisible by 4 because $m equiv o_E thick (mod 2)$ by the parity calculation of @reach[Section 4]. If $eta=theta'$, then $W(v)=p W(n)$ and $m_eta+1=p(m+1)$, so the whole condition is multiplied by $p$.

_Prescribing the class._ We use the eigenvalue $eta$ selected in @reach[Section 4] for $E$, which is the one with the smaller multiplicity if $4 divides d$. We prescribe the determinant $D$ for $eta$ if $eta=theta$, and $n D$ if $eta=theta'$, since $n det(V_theta) det(V_(theta'))$ is a square. Away from $2d$ these classes have exactly the required valuation parities, by $(k-r)(k-s)=p mu n$ and $p divides.not k-theta$. At the odd divisors of $d$ we use (A) of @reach[Lemma 3], and at 2 the stated local class. The Hasse invariant is adjusted at an odd divisor of $d$ or, for $4 divides d$, at 2 by (C). The determinant of the other eigenspace is then forced at every prime.]

*Fixed points, $p divides.not v$.* Then $L^G_ell$ is unimodular for $ell!=p$, of rank $a+N=t_r+t_s+1$ and determinant $p^N$, with $j dot j=v$ and (1). So at $ell!=p$ we can take the sum of a core for $(v,k,lambda,mu)$ and blocks as in @reach. The proof of @moore[Lemma 3] shows that a unimodular $ZZ_ell$-lattice of rank at least 6 together with a primitive characteristic vector $j$ is determined up to isometry by the rank, the determinant and $j dot j$. So $(L^G_ell,j)$ is isometric to $ZZ_ell^a perp chevron.l p chevron.r^N$ with $(1,...,1)$, if the determinant is $p^N$ up to squares.

#sec[3. The other part]
Let $K=QQ(zeta_p)$, $O=ZZ[zeta_p]$ and $K^+$ the real subfield. $L'$ is an $O$-module, and $x dot y=p^(-1)"tr"_(K\/QQ)h(x,y)$ for a positive definite Hermitian form $h$. For $L=ZZ^v$ one gets $K^N$ with the standard form. On it $(A-r)(A-s)=0$. We need the possible determinants $delta_theta in K^+$ of $h$ on the eigenspace $X_theta$ of dimension $u_theta$, modulo norms from $K$. At a prime $ell!=p$ the lattice $L'_ell$ has to be isometric to $O_ell^N$.

#theorem([Lemma 4.])[Let $frak(q)$ be a place of $K^+$ over a prime $q!=p$ that does not split in $K$. If $q divides.not d$, then $delta_theta$ is a norm at $frak(q)$. If $q divides d$ and $u_r,u_s>=1$, both classes of $delta_theta$ occur. For $q=2$ the two parity conditions in (1) hold automatically.]
#proof[$K\/K^+$ is unramified at $frak(q)$, so an element is a norm exactly if its valuation is even, and unimodular Hermitian lattices are determined by their rank @jac. If $q divides.not d$, the projections to the eigenspaces are integral and $O_frak(q)^N$ is the sum of two unimodular lattices. If $q|d$, we can also glue: on $chevron.l q chevron.r perp chevron.l -q chevron.r$ with $A=r$ on the first and $A=s$ on the second summand, generated by $e,e'$, add the vector $q^(-1)(e+e')$. The result is unimodular, $A$ is integral on it, and one copy changes the parity of the valuation of $delta_theta$. Finally $x dot x=2p^(-1)"tr"_(K^+\/QQ)h(x,x)$, and $h(x,A x)$ is real as well.]

The place $frak(p)$ over $p$ is tamely ramified in $K\/K^+$; a unit is a norm there exactly if its residue in $FF_p$ is a square. The places over $q$ do not split in $K$ exactly if $-1$ is a power of $q$ modulo $p$, that is, if $q$ has even order.

#theorem([Lemma 5 (reciprocity).])[Let signs $epsilon_frak(q)=plus.minus 1$ be given for the finite places of $K^+$ that do not split in $K$, almost all equal to 1, and set every real sign equal to 1. A positive definite Hermitian space of dimension $u>=1$ whose determinant has at each such place the norm residue symbol $epsilon_frak(q)$ exists if and only if the product of all $epsilon_frak(q)$ is 1.]
This is the exact sequence of class field theory for the quadratic extension $K\/K^+$ @scharlau[Ch. 10]. At the real places the symbols are 1.

#sec[4. Proof of Theorem 1]
*The prime $p$.* $ZZ_p [G]$ is a local ring with residue field $FF_p$, and 2 is a unit. So a unimodular Hermitian form over it can be diagonalized, and it is determined by its rank and the class of its determinant $c$ in $FF_p^times\/(FF_p^times)^2$. Let $beta$ be any class. We write $ZZ_p [G]^n=M perp M'$ with $M$ free of rank $u$ and determinant $beta$; then $M'$ is free of rank $n-u>=3$ and contains a vector $w$ for which $S w$ is primitive in $M'^G$ and $S w dot S w=v$. Orthogonal matrices over $ZZ_p$ act transitively on the primitive vectors of $ZZ_p^n$ of a given norm, and they are also isometries of $ZZ_p [G]^n$. So we may take $j=S w$. Let $A=theta$ on $M$ and $A x=theta' x+mu\/(k-theta) (x dot j)j$ on $M'$. This is integral, $A j=(theta'+mu v\/(k-theta))j=k j$, and (1) holds. The form $(,)$ on $M^G=S M$ has the determinant $epsilon(c)$ with the augmentation $epsilon$, and $h$ on the part without fixed vectors has the determinant $c(zeta_p)$. Both have the residue $beta$.

*Existence.* By Lemma 3 there are positive integers $D$ that are allowed for $E inter V_theta$. Let $beta$ be the class of $D$ modulo $p$. If (a) holds, let $q|d$ be a prime of even order modulo $p$. By Lemma 4 we can choose the symbol at one place over $q$ freely, and by Lemma 5 there is a Hermitian space $X_theta$ with the symbol at $frak(p)$ given by $beta$. If (a) does not hold, all prime divisors of $d$ have odd order and are squares modulo $p$. So $beta$ is the class of the part of $D$ prime to $d$, which is $v_theta$ up to squares (the prime 2 is included for odd $d$, since its exponent in $det(E inter V_theta)$ is then $v_2(v)$ or 0 as in @vt). If (b) holds, $beta$ is a square, and we take $X_theta$ with all symbols 1.
The space $X_(theta')$ is determined by $X_theta perp X_(theta')=K^n$. Now $V=E times.o QQ$ (with the form multiplied by $p$) plus $X_theta perp X_(theta')$ is a rational space with $A$, $j$ and $sigma$. At each $ell!=p$ we have the lattice $L^G_ell perp L'_ell$ from Lemmas 3 and 4. At $p$ we have the lattice above; its rational invariants are those of $V$ by the choice of $beta$. The intersection of these lattices, as in @reach[Section 4], is the lattice we want. At the primes $ell!=p$ the pair $(E_ell,j)$ is isometric to $(ZZ_ell^n,(1,...,1))$ by @moore[Lemma 3], and $L'_ell tilde.equiv O_ell^n$.

*Necessity.* If (a) does not hold, all symbols of $delta_theta$ away from $frak(p)$ are 1 by Lemma 4 and since the places over the prime divisors of $d$ split. So the symbol at $frak(p)$ is 1. By the definition of the symmetry the situation at $p$ is as above, with some $beta$, so $det(E inter V_theta)$ is a square modulo $p$. Its part prime to $d$ is $v_theta$ up to squares, and the prime divisors of $d$ are squares modulo $p$. $square$

#sec[5. The missing Moore graph]
Here $r=7$, $s=-8$, $d=15$, $k-r=50$, $k-s=65$ and $v=2 dot 5^3 dot 13$. Since $-1$ is not a square modulo 15, SRG lattices exist. Let $D$ be the determinant of the fixed part of the eigenspace of $-8$, modulo squares. At $ell!=p$ we use cores and blocks of @reach: at 13 the exponent of $D$ is odd, because $13 divides 65$; at 2 the fixed eigenlattice for $-8$ is even and unimodular, so the odd part of $D$ is $equiv(-1)^(t_(-8)\/2)$ modulo 4; at 3 and 5 the class and the Hasse invariant are free. So
$ D=13 dot 3^x dot 5^y dot p^z. quad quad (2) $
The determinant $p^N$ of the whole fixed lattice is attainable at 2, since $p^N equiv (-1)^((a+N-v)\/2)$ modulo 4 and replacing one plane $H$ by the even plane of determinant 3 changes the unit class by 5 modulo 8. There is always a prime 3 or 5 different from $p$, where the Hasse invariant can be adjusted.

*$p=13$.* Theorem 1 applies: $n=250$, $theta=7$, $u=133$, $n-1-u=116$, and 5 has order 4 modulo 13.

*$p=7,11,19$.* Here $p divides.not 15 v$. The lattice $ZZ_p^a$ contains $(1,...,1)$, whose norm $a equiv v$ is a unit, so that $L_p=ZZ_p j perp T_7 perp T_(-8) perp ZZ_p [G]^(u_7) perp ZZ_p [G]^(u_(-8))$ with unimodular $T_theta$ of rank $t_theta-u_theta$ on which $sigma$ is trivial. We let $A$ be $7$ and $-8$ on the summands, and we choose $T_(-8)$ with the quadratic character $alpha$ that it has for the fixed graph. For the star the eigenvector for $-8 equiv -1 thick (mod 7)$ has norm $2+7c equiv 2$, a square; for the pentagon modulo 11 the eigenspace of $-8 equiv 3$ has a determinant which is not a square; for one vertex $T_(-8)=0$. So $alpha=1,-1,1$. Let $beta$ be the class of the determinant on the free part $ZZ_p [G]^(u_(-8))$. As in Section 4, $z=u_(-8)$ modulo 2, the class of $D p^(-z)$ modulo $p$ is $alpha beta$, and the symbol of $delta_(-8)$ at $frak(p)$ is $beta$.
For $p=7$, $z$ is odd and $t_(-8)\/2=109$; so $x$ is even. With $y=1$ we get $65 equiv 2$, a square modulo 7, and $beta=1$.
For $p=11$, $z$ is even, $t_(-8)\/2=70$, and $x$ is even. Here 3 and 5 have the odd order 5 modulo 11, so $beta=1$ is forced, and $D$ must not be a square modulo 11. Indeed $13 equiv 2$ is not a square. This is the only place where a contradiction was possible.
For $p=19$, $z$ is even, $t_(-8)\/2=40$, and $x$ is even. $D=13$ is not a square modulo 19, $beta=-1$, and one glued block at 3, which has order 18 modulo 19, gives the symbol $-1$ there.

*$p=3$.* Let $e$ be the vector $(1,...,1)$ on the ten fixed coordinates and zero elsewhere. We have $3250=10 kappa^2$ with $kappa equiv 1 thick (mod 3)$ in $ZZ_3$, and $j+kappa e$ has a norm prime to 3. The negative of the reflection in $j+kappa e$ commutes with $sigma$ and sends $j$ to $kappa e$. So we may take $kappa e$ for $j$. On its complement in $ZZ_3^(10)$ let $A=5A_P+2$ with the adjacency matrix $A_P$ of the Petersen graph, whose eigenvalues 1 and $-2$ give 7 and $-8$. On the 1080 free summands let $A$ be 7 (572 times), $-8$ (504 times) and $7-5S$ (4 times); the last one is $-8$ on the fixed vectors and 7 on the others. The multiplicities are those of the table. The eigenspace of $-2$ of the Petersen graph has the determinant $3^4 dot 5$ up to squares of units in $ZZ_3$, so $D$ must be $3^(512) dot 5$ up to squares in $QQ_3$. With (2) and $t_(-8)\/2=256$ we need $5^y equiv 1 thick (mod 4)$ and $13 dot 5^y equiv 5 thick (mod 3)$, and $y=1$ satisfies both. The form on the free part is the standard one, so the symbol at $frak(p)$ is 1, and we choose the other symbols 1.

*$p=5$.* Now 5 divides $d$ and $v$, and $N=650$. We look for $A=B_0+S B_1$ with symmetric matrices over $ZZ_5$ on $ZZ_5 [G]^(650)$. It acts as $B_0$ on the part without fixed vectors and as $B=B_0+5B_1$ on the fixed part. Let $w=(1,...,1)$, so $j=S w$ and $(w,w)=650$. There are a unimodular sublattice $U in.rev w$ of rank 3 and $y in U$ with $(y,w) equiv 3 thick (mod 5)$. Then $x=w+5y$ has $(x,x)=5c$ with $c=130+2(y,w)+5(y,y) equiv 1 thick (mod 5)$. On $U$ put
$ B_0=7-15/((x,x)) x x^T, quad quad B=7+1/13 w w^T. $
Both are integral. $B_0$ has the eigenvalues $7,7,-8$. $B w=57w$, and $B$ is 7 on the complement of $w$. Modulo 5 their difference is $(1\/13+3\/c)w w^T equiv 0$. On the complement of $U$, of rank 647, we take for $A$ the operators
$ 7 quad (343-c_0 "times"), quad -8 quad (303-4c_0 "times"), quad 7-3S quad ("once"), quad -8+3S quad (5c_0 "times") $
for the row $c=c_0$ of the table. The last two exchange the eigenvalues on the fixed vectors. This gives the multiplicities of the table. Let the coefficient lattices of the four kinds have the determinants $d_1,...,d_4$, where $d_4=1$ if $c_0=0$ and only the product $d_1 d_2 d_3 d_4$ with $det U$ is prescribed. Then $D=5^(t_(-8))d_2 d_3$ up to squares, and the symbol of $delta_(-8)$ at $frak(p)$ is the Legendre symbol of $d_2 d_4$, since $(x,x)=5c$ is a square in the completion of $K^+$ at 5, as $5=(sqrt(5))^2$ and $c equiv 1$ modulo 5. As $t_(-8)\/2$ is even, $x$ is even in (2), and $D=13$ is not a square modulo 5. So we take for $d_2$ a non-square and $d_3=d_4=1$, and $d_1$ such that the whole form is the standard one. The symbol at $frak(p)$ is $-1$. The prime 3 has order 4 modulo 5, and one glued block there gives the product 1. $square$

#sec[6. Checks]
The program #run[check/prime_symmetries.py] (Python 3, standard library, exact fractions, about 40 seconds) takes the 1221 open sets of Brouwer's table @btab and all odd primes $p$ with $p divides v$, $p divides.not d$ that satisfy the bounds of Theorem 1. These are 1082 pairs. In 39 of them neither (a) nor (b) holds, and the search described in Sections 2 to 4 finds no lattice. In the other 1043 it constructs the local lattices for $E$ as explicit matrices, checks all axioms and the local invariants, and the two product formulas. For the Moore graph it goes through the 17 rows of the table of Theorem 2 and checks the multiplicities, the determinant $D$, the Hasse invariants, the matrices $B_0$, $B$ for $p=5$, the Petersen block for $p=3$ and the characters $alpha$ of the fixed graphs.

#v(4pt)
#text(size:9pt,fill:grey)[The results, the proofs and the program were developed with the AI system Claude Opus 5.6 (Anthropic). A reader model of another family checked them. No human referee has read the note yet.]

#v(6pt)
#set text(size:9pt)
#bibliography("refs.yml",title:text(font:sans,size:12.5pt,fill:dark)[References],style:"ieee")
