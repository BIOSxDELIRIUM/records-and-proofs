#set document(title: "Antipodal covers of complete graphs and sums of two squares", author: "BIOS × Delirium Research Lab")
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
    #h(1fr) Research note #h(5pt) · #h(5pt) 2 January 2027
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    Antipodal covers and sums of two squares #h(1fr) Working paper #h(7pt) / #h(7pt)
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
#set table(stroke:(x:none,y:0.48pt+linec),align:(x,y)=>if x==0 {left+horizon} else {right+horizon},inset:(x:6pt,y:5.2pt))
#show table: set par(justify:false)
#let ang(x)=$chevron.l #x chevron.r$
#let odd="odd"
#let Md(k)=$thick (mod #k)$

#label[ALGEBRAIC GRAPH THEORY   /   INTEGRAL LATTICES]
#v(6pt)
#text(size:23pt,fill:dark,weight:"semibold")[Antipodal covers of complete graphs and sums of two squares]
#v(2pt)
#text(size:13pt,fill:grey)[What identities and parities can exclude, for every $n$]
#v(8pt)
In December 2026 Plummer and Kovaľ excluded 101 parameter sets of antipodal distance-regular covers of complete graphs $K_n$, $n<=1300$, by a test at the prime 2 @pk. Four infinite families are known to be excluded by arguments of this kind @dak @pk.
We determine how far such lattice arguments reach, for all $n$. Replace the lattice $ZZ^(r n)$ on which the relations of a cover act by an arbitrary positive definite unimodular lattice, and keep the identities of the association scheme and the parities, formula (2) below. We call this a _cover lattice_.
Let $(n,r,c)$ be admissible parameters with integral eigenvalues $a>0>b$. There is no cover lattice, and hence no cover, if for $z=a$ or $z=b$ the numbers $a-b$ and $gcd(z+1,r)$ are sums of two coprime squares and one of four simple congruences for this $z$ holds (Theorem 1). For all other admissible parameters a cover lattice exists (Theorem 2).
Then the identities and the parities give no contradiction, as long as one does not use that the lattice is $ZZ^(r n)$.

#sec[1. Results]
_Parameters._ Let $n>=3$, $r>=2$, $c>=1$. An antipodal distance-regular $r$-fold cover of $K_n$ with $c_2=c$ has intersection array ${n-1,(r-1)c,1;thin 1,c,n-1}$ and $N=r n$ vertices @gh. Besides $n-1$ and $-1$ its eigenvalues are $a>0>b$ with
$ a b=1-n, quad a+b=n-2-r c. quad quad (1) $
We assume that $a$ and $b$ are integers and put $Delta=a-b$. The eigenvalues $-1,a,b$ have multiplicities $m_F=n-1$, $m_a=n(r-1)|b|\/Delta$, $m_b=n(r-1)a\/Delta$. We call $(n,r,c)$ _admissible_ if $a,b,m_a,m_b$ are integers, $(r-1)c<=n-2$, and $c$ is even whenever $n$ and $r$ are both even. Every cover with integral eigenvalues is admissible. The last condition holds because the neighbours of a vertex induce a regular graph of degree $n-2-(r-1)c$ on $n-1$ vertices.

_Definition._ Let $A_0=I$, and let $A_1,A_2,A_3$ be the relations "adjacent", "at distance 2" and "in the same fibre". A _cover lattice_ for $(n,r,c)$ is a positive definite unimodular lattice $L$ of rank $N$ with self-adjoint endomorphisms $A_0=1,A_1,A_2,A_3$, which multiply as in the association scheme of a cover, and a primitive vector $j$ with $j dot j=N$, such that the eigenspaces have the dimensions above and for all $x in L$
$ sum_i A_i x=(x dot j)j, quad quad x dot x equiv x dot j, quad x dot A_i x equiv 0 Md(2) quad (i>=1). quad quad (2) $
A cover gives the cover lattice $ZZ^N$ with $j=(1,...,1)$. Conversely a cover lattice with $L tilde.equiv ZZ^N$ comes from a cover: by (2) the coordinates of $j$ are odd, so we may take $j=(1,...,1)$. The traces of $A_i$ and $A_i^2$ are those of a cover, and $A_i j=k_i j$ with the valency $k_i$; hence $sum_(s,t) (A_i)_(s t)((A_i)_(s t)-1)=0$ for $i>=1$. So all $A_i$ are 0/1-matrices, and their diagonals are 0 for $i>=1$.

Let $z$ be one of $a,b$ and $z'$ the other one. We call $z$ _rigid_ if $a-b$ and $gcd(z+1,r)$ are both sums of two coprime squares, that is, if neither of them is divisible by 4 or by a prime $equiv 3 Md(4)$.

#theorem([Theorem 1.],[Let $(n,r,c)$ be admissible and let $z in {a,b}$ be rigid. There is no cover lattice for $(n,r,c)$, and hence no antipodal distance-regular $r$-cover of $K_n$ with $c_2=c$, if one of the following holds:
#v(2pt)
(i) $r$ is even and $n equiv 6 Md(8)$;\
(ii) $n$ is odd, $r$ is even, $z$ is even and $|z'| equiv 3 Md(4)$;\
(iii) $n$ is odd, $r equiv 2 Md(4)$, $z$ is odd and $r\/2 equiv.not (-1)^(z'\/2) Md(4)$;\
(iv) $n$ is odd, $r equiv 3 Md(4)$, and either $a-b$ is odd and $z'$ is even, or $a-b$ is even and $4 divides z'$.])

_Examples._ For $(22,6,4)$ we have $a=3$, $b=-7$. Since $a-b=10=1+9$, $gcd(4,6)=2=1+1$ and $22 equiv 6 Md(8)$, there is no graph with array ${21,20,1;1,4,21}$. For $(25,3,7)$ we have $a=6$, $b=-4$; here $10=1+9$, $gcd(7,3)=1=1+0$ and $4 divides b$, so (iv) excludes ${24,14,1;1,7,24}$.

#theorem([Theorem 2.],[For every admissible $(n,r,c)$ that is not excluded by Theorem 1 there is a cover lattice.])

So an admissible $(n,r,c)$ has no cover lattice if and only if it satisfies the conditions of Theorem 1 for some rigid $z$. There are 5938 parameter sets with $n<=1300$ that pass the usual conditions (integrality, Krein conditions, absolute bound, handshake lemma). Theorem 1 excludes 101 of them, the same as in @pk[Table 2]. For $n<=4000$ it excludes 276 of 18130.

_Known families._ Each takes one line. (A) $n=q^2$, $r=3$, $q equiv 2 Md(3)$, all primes of $q$ are $equiv 1 Md(4)$ (@dak[Cor. 5.3], @pk[Thm. 4.1]): $a=1+q$, $b=1-q$, $a-b=2q$, $gcd(q+2,3)=1$, $4 divides b$, case (iv). (B) $n=4c^2+2c-1$, $r=4c+2$, all primes of $4c+1$ are $equiv 1 Md(4)$ (@pk[Thm. 4.2]): $a=2c-1$, $b=-2c-2$, $a-b=4c+1$, $gcd(2c,r)=2$, $r\/2=2c+1 equiv.not (-1)^(c+1)$, case (iii). (C) $n=6q^2-q$, $r=6$, $c=q^2$, where $q$ or $q\/2$ is odd with all primes $equiv 1 Md(4)$ (@pk[Thm. 4.3]): $a=2q-1$, $b=-3q-1$, $a-b=5q$, $gcd(2q,6)=2$, case (iii) for odd $q$ and (i) for even $q$. (D) $n=s^2$, $r c=s^2-4$, all primes of $s$ and of $r\/gcd(r,s-2)$ are $equiv 1 Md(4)$, and $gcd(r,s-2) equiv 3 Md(4)$ (@dak[Thm. 5.2]): $a=1+s$, $b=1-s$, $a-b=2s$, $gcd(s+2,r)=r\/gcd(r,s-2)$, case (iv).

_What is new and what is not._ Each single exclusion is of the kind found by Plummer and Kovaľ @pk; by their count 25 of the 101 also follow from the rank congruence of Dakessian @dak. New to our knowledge are the closed form for all $n$ and the converse, Theorem 2. We make no claim of priority. Theorem 2 is a statement about a method. It does not say that the covers exist, and arguments of another kind exclude further parameter sets, for instance counting in large cliques @bound.

#sec[2. Notation]
Put $u=a+1$, $w=b+1$. From (1) we get
$ u w=-r c, quad n=u+w-u w, quad Delta=u-w>=2, quad (n-1-a)(n-1-b)=(n-1)r c. quad quad (3) $
The eigenspaces are $V_0=QQ j$, $V_F$ (eigenvalue $-1$), $V_a$, $V_b$. On them $(A_1,A_2,A_3)$ acts by the rows
$ 0:(n-1,(r-1)(n-1),r-1), quad F:(-1,1-r,r-1), quad a:(a,-a,-1), quad b:(b,-b,-1). $
We write $P_i (t)$ for the entry of row $t$ and $t equiv t' Md(q)$ if the rows agree modulo $q$. Then $a equiv b$ iff $q divides Delta$, $F equiv z$ iff $q divides gcd(z+1,r)$, and $0 equiv F$ iff $q divides n$. Let a prime $p$ divide $r$. By (3) $F equiv a$ or $F equiv b Md(p)$. If $p divides.not n$, this holds for exactly one of $a,b$, and the other one agrees with the row 0 even modulo $p^(v_p (r))$. If $p divides n$, all four rows agree modulo $p$, and $p divides Delta$.

For a quadratic space $V$ over $QQ_p$ let $d(V) in QQ_p^*\/QQ_p^(*2)$ be the determinant and $c_p (V)=product_(i<k) (alpha_i,alpha_k)_p$ the Hasse symbol, where $V tilde.equiv ang(alpha_1\,...\,alpha_m)$. We write $odd(x)$ for the odd part of $x$; it is well defined modulo 4 for $x in QQ_2^*\/QQ_2^(*2)$. $H$ and $E$ are the even unimodular planes over $ZZ_2$ with the matrices $(0 thick 1; 1 thick 0)$ and $(2 thick 1; 1 thick 2)$. A cover lattice over $ZZ_p$ is defined as above with $ZZ_p$ in place of $ZZ$, without positivity; the parities only matter for $p=2$.

#theorem([Lemma 1 (local–global principle).],[A cover lattice exists if and only if there are positive square-free integers $D_F,D_a,D_b$ composed of primes $p divides 2r n Delta$, with $N D_F D_a D_b$ a square, and for each such $p$ a cover lattice over $ZZ_p$ with $d(V_t)=D_t$ and $product_p c_p (V_t)=1$ for $t=F,a,b$.])
#proof[The matrix $(P_i (t))$ has determinant $plus.minus r^2 n Delta$. So for $p divides.not r n Delta$ the projections to the eigenspaces are integral over $ZZ_p$, and the parts of $L times.o ZZ_p$ in $V_F,V_a,V_b$ are unimodular. Hence "only if" follows from the product formula for Hilbert symbols; the symbol at infinity is trivial. Conversely, by the existence theorem for rational quadratic forms @serre[Ch. IV, 3.3] there are positive definite rational spaces $V_t$ of determinant $D_t$ with the given Hasse symbols for $p divides 2r n Delta$ and $c_p (V_t)=1$ for all other $p$. Let $A_i$ act on $V=QQ j perp V_F perp V_a perp V_b$ by $P_i (t)$. For $p divides 2r n Delta$ the spaces $V_t times.o QQ_p$ and those of the given lattice have the same dimension, determinant and Hasse symbol, so they are isometric, and the given lattice embeds into $V times.o QQ_p$ compatibly with the eigenspaces and $j$; for the other primes take $ZZ_p j$ plus unimodular lattices in the $V_t times.o QQ_p$, almost always those of a fixed lattice. The lattice in $V$ with these localizations has all required properties.]

#sec[3. What is forced at the prime 2]
#theorem([Lemma 2.],[Let $L$ be a cover lattice over $ZZ_2$, $S subset {0,F,a,b}$, $V_S=plus.o.big_(t in S)V_t$, $m=dim V_S$. Let $sum gamma_i A_i=f E_S$, where $E_S$ is the projection onto $V_S$, $f != 0$, all $gamma_i in ZZ_2$ and at least one $gamma_i$ is a unit. Put $(T,M)=(N,8)$ if $gamma_0$ is odd, $(0,8)$ if $gamma_0$ is even and $0 in.not S$, $(0,4)$ if $gamma_0$ is even and $0 in S$. If $v_2 (f)<=v_2 (M)-2$, then $V_S$ with the form $f dot (x dot y)$ contains a unimodular $ZZ_2$-lattice with a characteristic vector of norm $equiv T\/f Md(4)$. In particular, the parity of $v_2 (d(V_S))$ and $odd(d(V_S))$ modulo 4 are the same for all $L$.])
#proof[Write $ang(x\,y)=f dot (x dot y)$ on $V_S$. On $E_S L$ we have $ang(E_S x\,E_S y)=x dot sum gamma_i A_i y in ZZ_2$ and $ang(E_S x\,E_S x) equiv gamma_0 (x dot x) equiv gamma_0 (x dot j) Md(2)$. Let $K supset E_S L$ be a maximal integral lattice in $(V_S,ang(\,))$ and $K^\#$ its dual. If $y in K^\#$, then $(f y) dot x=ang(y\,E_S x) in ZZ_2$ for all $x in L$, so $f y in L$. As $K$ is maximal, its Jordan components have scale 1 or 2, and norms are even on the second one. So there is a vector $h in K$ with $ang(h\,x) equiv ang(x\,x) Md(2)$ for all $x in K$. Every $h' in h+2K^\#$ has the same property. For such $h'$ put $zeta=f h' in L$. Then $zeta dot x equiv gamma_0 (j dot x) Md(2)$ for all $x in L$, and so $zeta=gamma_0 j+2ell$ with $ell in L$. If $gamma_0$ is odd, then $zeta dot zeta=gamma_0^2 N+4(gamma_0 thin j dot ell+ell dot ell) equiv N Md(8)$. If $gamma_0$ is even, then $zeta=2ell'$ with $ell' in L$ and $zeta dot zeta=4 ell' dot ell' equiv 4 ell' dot j Md(8)$, which is 0 if $0 in.not S$, because then $zeta dot j=0$. So $ang(h'\,h')=zeta dot zeta\/f equiv T\/f$ modulo $(M\/f)ZZ_2 subset 4ZZ_2$. We compare $h'=h+2y$, $y in K^\#$, with $h$ and get $4(ang(h\,y)+ang(y\,y)) in 4ZZ_2$. Here $ang(h\,y) in ZZ_2$, since $h in K$. So $ang(y\,y) in ZZ_2$, the lattice $K+ZZ_2 y$ is integral, and $y in K$. Therefore $K$ is unimodular. If $K$ is $ang(u_1) perp ... perp ang(u_m)$ and has a characteristic vector of norm $tau$, then $tau equiv sum u_i equiv m+2k Md(4)$, where $k$ is the number of $u_i equiv 3 Md(4)$, so $det K equiv (-1)^((tau-m)\/2) Md(4)$. If $K$ is even, this holds as well, with $tau equiv 0$.]

#theorem([Lemma 3.],[If $z$ is rigid, then the parity of $v_2 (d(V_z))$ and $tau_z:=odd(d(V_z))$ modulo 4 are the same for all cover lattices over $ZZ_2$.])
#proof[Exchanging $a$ and $b$ exchanges $u$ and $w$ and changes the sign of $Delta$; so let $z=a$. Using (3) one checks on the four eigenspaces, with $J=sum A_i$,
$ -r w I+r(A_1+I)+w(A_3+I)-J &=r Delta thin E_({a}), quad quad &(4) \
  -w I+(A_1+I)+(w\/r)(A_3+I)+(w(u-2)\/N) J &=Delta thin E_({0,a}). &(5) $
In (4) the coefficient of $A_2$ is $-1$. In the basis $I,A_1+I,A_3+I,J$ the left side of (5) has a coefficient 1, so some $gamma_i$ is a unit if they all lie in $ZZ_2$.

_$r$ odd._ Then $4 divides.not Delta$, and we use (4): $v_2 (f)<=1$, $0 in.not S$. _$n$ odd, $r$ even._ Then $Delta$ is odd by (1). If $a$ is odd, then $b$ is even, $w$ is odd, $v_2 (u)=v_2 (r c)>=v_2 (r)$, and $r equiv 2 Md(4)$ because $a$ is rigid; we use (4) with $v_2 (f)=1$. If $a$ is even, then $u$ is odd, $v_2 (w)=v_2 (r c)>=v_2 (N)$, and we use (5) with $v_2 (f)=0$. _$n$ and $r$ even._ Then $u$, $w$ and $c$ are even, $Delta equiv 2 Md(4)$, so one of $u,w$ is 2 and the other 0 modulo 4, and $n equiv 2 Md(4)$. If $v_2 (r)=1$, then $v_2 (w)>=1$ and $v_2 (w)+v_2 (u-2)>=2=v_2 (N)$. If $v_2 (r)>=2$, then $v_2 (u)=1$, $v_2 (w)=v_2 (r)+v_2 (c)-1>=v_2 (r)$ and $v_2 (w)+v_2 (u-2)>=v_2 (r)+2>v_2 (N)$. So (5) has coefficients in $ZZ_2$ and $v_2 (f)=1$. If $gamma_0$ is odd, Lemma 2 applies to $S={0,a}$. If $gamma_0$ is even, it applies to $Delta I$ minus (5), which is $Delta thin E_({F,b})$. This fixes the class of $d(V_F)d(V_b)$, and that of $d(V_a)$, because $N d(V_F)d(V_a)d(V_b)=det L equiv 1 Md(4)$: the lattice $L$ is unimodular and has the characteristic vector $j$, whose norm is the rank $N$.]

#sec[4. Local lattices]
We build cover lattices over $ZZ_p$ as orthogonal sums. One summand, the _kernel_ $K_p$, contains $j$. The others lie in $V_F plus.o V_a plus.o V_b$; they have to be unimodular and stable under the $A_i$, and for $p=2$ the numbers $x dot x$ and $x dot A_i x$ have to be even. $ang(alpha)_t$ is a line of norm $alpha$ in $V_t$.

_Odd $p divides r n Delta$._ If $p divides.not N$, let $K_p=ang(N)_0$. If $p$ divides exactly one of $n,r$, let $t$ be the row with $t equiv 0 Md(p^rho)$, $rho=v_p (N)$ (Section 2: $t=F$ or $t in {a,b}$); take $K_p=ZZ_p j+ZZ_p p^(-rho)(j+y)$ in $ang(N)_0 perp ang(-N)_t$, where $y$ generates the second line. If $p$ divides $n$ and $r$, let $x=x_0+x_F+x_a+x_b$ with $x_t in V_t$ of norm $m_t\/N$ ($m_0=1$) and $K_p=sum ZZ_p A_i x$. The Gram matrix of this kernel is $"diag"(1,n-1,(r-1)(n-1),r-1)$, and $j=J x$. The _base lattice_ is $K_p perp U_F perp U_a perp U_b$ with unimodular $U_t subset V_t$ of arbitrary unit determinant. There are two modifications for rows $t equiv t' Md(p)$.

(T) _Toggle:_ replace $ang(1)_t perp ang(1)_(t')$ by $ZZ_p x+ZZ_p p^(-1)(x+y)$ in $ang(p)_t perp ang(-p)_(t')$. This changes the parity of $v_p$ of $d(V_t)$ and of $d(V_(t'))$.

(S) _Switch:_ choose a unit $q$ such that $-q$ is not a square, and replace $ang(1\,q)_t perp ang(1\,q)_(t')$ by the lattice generated by $P=p ang(1\,q)_t$ and all $p^(-1)(x+x')$, where $x in P$ and $x'$ is its copy in $-p ang(1\,q)_(t')$. This does not change determinants and changes the sign of $c_p (V_t)$ and of $c_p (V_(t'))$, because $(p,p q)_p=(-p,-p q)_p=(p,-q)_p=-1$.

_$p=2$._ Write $N=2^rho N'$ with $N'$ odd. If $N$ is odd, $K_2=ang(N)_0$. If exactly one of $n,r$ is even, let $t=F$ or $t$ the even one of $a,b$, respectively; then $t equiv 0 Md(2^rho)$, and $K_2=ZZ_2 j+ZZ_2 g$ with $g=2^(-rho)(j+y)$ in $ang(N)_0 perp ang(2^rho theta)_t$, $theta=2^rho-N'$. Here $g dot g=1$, $g dot j=N'$, and $g dot A_i g=N'(P_i (0)-P_i (t))\/2^rho+P_i (t)$ is even for $i=1,3$, hence also for $i=2$. If $n$ and $r$ are even, $K_2=sum ZZ_2 A_i x$ as above; the parities hold because $c$ is even. The base lattice is $K_2 perp U_F perp U_a perp U_b$ with even unimodular $U_t$. Let $delta_t$ be the rank of $K_2$ in $V_t$. The numbers $m_t-delta_t$ are even, except that $m_a-delta_a$ and $m_b-delta_b$ may both be odd. This needs $4 divides Delta$: otherwise $m_z Delta=n(r-1)|z'|$ shows that $m_z$ is even for odd $r$, $m_z equiv z+1 Md(2)$ for odd $n$ and even $r$, and $m_z$ is odd for even $n,r$. In the exceptional case we add the summand $ZZ_2 x+ZZ_2 1/2 (x+y)$ in $ang(2)_a perp ang(-2)_b$. Replacing a plane $H$ by $E$ in $U_t$ multiplies $d(V_t)$ by $-3$, that is, by 5.

(T) _Toggle_ for $t equiv t' Md(4)$: replace $H_t perp H_(t')$ by two copies of $ZZ_2 x+ZZ_2 1/2 (x+y)$ in $ang(2)_t perp ang(-2)_(t')$. This multiplies $d(V_t)$ and $d(V_(t'))$ by $-1$.

(S) _Switch_ for $t equiv t' Md(2)$: replace $E_t perp E_(t')$ by the lattice generated by $2E_t$ and all $1/2 (x+x')$ in $2E_t perp -2E_(t')$. This does not change determinants and changes the sign of both Hasse symbols, because $c_2 (E)=-1$ and $c_2 (2E)=c_2 (-2E)=1$. An even unimodular lattice of rank at least $2k+2$ contains $k$ copies of $E$, since $E perp E tilde.equiv H perp H$.

All these are cover lattices over $ZZ_p$; this is a direct check.

#sec[5. Proof of Theorem 1]
_The value of $tau_z$ for rigid $z$._ By Lemma 3 we can compute it on the base lattice. Recall $m_z Delta=n(r-1)|z'|$.

_$r$ odd._ The kernel has no part in $V_z$, $m_z$ is even, and $tau_z equiv (-1)^(m_z\/2)$. If $r equiv 1 Md(4)$, then $4 divides m_z$ and $tau_z equiv r$. If $r equiv 3 Md(4)$, then $tau_z equiv.not r$ iff $4 divides m_z$ iff $n z'\/Delta$ is even. This does not happen for even $n$, because then $a,b$ are odd and $Delta equiv n equiv 2 Md(4)$. For odd $n$ it is case (iv).

_$n$ odd, $r$ even._ Here $Delta equiv 1 Md(4)$. If $z$ is odd, then $z'$ is even, $r equiv 2 Md(4)$, and $tau_z equiv (-1)^(m_z\/2)=(-1)^(z'\/2)$; so $tau_z equiv.not odd(r)$ is case (iii). If $z$ is even, then $d(V_z)$ is $2^rho theta (-1)^((m_z-1)\/2)$ up to a factor 5. We have $N'=n odd(r)$, $theta equiv (r-1)N' Md(4)$, both for $rho=1$ and for $rho>=2$, and $(-1)^((m_z-1)\/2) equiv m_z equiv n(r-1)|z'| Md(4)$. So $tau_z equiv odd(r)|z'|$, and $tau_z equiv.not odd(r)$ is case (ii).

_$n$ and $r$ even._ Then $Delta equiv n equiv 2 Md(4)$, $m_z$ is odd, and $d(V_z)$ is $(m_z\/N)(-1)^((m_z-1)\/2)$ up to a factor 5. So $tau_z equiv odd(N)=odd(n)odd(r)$, and $tau_z equiv.not odd(r)$ is case (i).

_The other side._ Let $L$ be a cover lattice, $z$ rigid and $D_z$ the square-free part of $det V_z$. Let $p$ be an odd prime with $v_p (D_z)$ odd. Then $z equiv t Md(p)$ for another row $t$; otherwise the projection of $L times.o ZZ_p$ to $V_z$ is a unimodular summand. If $t in {F,z'}$, then $p$ divides $Delta$ or $gcd(z+1,r)$, and $p equiv 1 Md(4)$. Otherwise only $t=0$ occurs, $p divides r$, $p divides.not n$, and the projection to $V_0 plus.o V_z$ is unimodular with determinant $N d(V_z)$; so $v_p (D_z) equiv v_p (r) Md(2)$. Every prime $p equiv 3 Md(4)$ that divides $r$ is of this second kind, because it divides neither $gcd(z+1,r)$ nor $Delta$, and hence not $n$. Therefore
$ odd(D_z) equiv odd(r) Md(4). quad quad (6) $
By Lemma 3 $odd(D_z) equiv tau_z$. In the cases (i)–(iv) this is a contradiction. So there is no cover lattice and no cover. $square$

#sec[6. Proof of Theorem 2]
Let $m_F,m_a,m_b>=12$; the other cases follow at the end.

_Determinants._ Fix base lattices for all $p divides 2r n Delta$, and let $D_t$ be the product of the $p$ for which $v_p (d(V_t))$ is odd. Since the base lattices are unimodular, $N D_F D_a D_b$ is a square. Let $delta_t=0$ if $odd(D_t) equiv odd(d(V_t times.o QQ_2)) Md(4)$ and $delta_t=1$ otherwise, $delta_t in FF_2$. At 2 we have $N product d(V_t) equiv 1 Md(4)$ as in the proof of Lemma 3, and so $delta_F+delta_a+delta_b=0$. A toggle of $t,t'$ at 2 or at a prime $p equiv 3 Md(4)$ changes both $delta_t$ and $delta_(t')$ (with $D_t$ and $D_(t')$ computed anew) and not the third one. By Section 2 such toggles exist for the pair $a,b$ iff $Delta$ is not a sum of two coprime squares, and for the pair $F,z$ iff $gcd(z+1,r)$ is not. So $z in {a,b}$ is rigid iff no toggle touches it. For rigid $z$ we have $delta_z=0$, because (6) holds for the base lattices and (i)–(iv) are excluded.

We claim that at most two toggles make $delta=0$. If toggles exist for two different pairs, they generate all vectors of even weight. If there are none, then $delta_a=delta_b=0$, and $delta_F=0$ follows. If they exist for one pair $F,z$ only, then $z'$ is rigid, $delta_(z')=0$, and one toggle is enough. If they exist for the pair $a,b$ only, we have to show $delta_F=0$. Every odd prime $p divides r$ divides $gcd(a+1,r)$ or $gcd(b+1,r)$, so $p equiv 1 Md(4)$; hence $odd(r) equiv 1$ and $odd(D_F) equiv odd(n) Md(4)$. At 2 the number $odd(d(V_F))$ is $(-1)^((n-1)\/2) equiv n$ for odd $n$; it is $theta (-1)^((n-2)\/2) equiv N'$ for even $n$ and odd $r$; and it is $(n-1)odd(N)(-1)^((n-2)\/2) equiv odd(N)$ for even $n,r$. In each case it is $equiv odd(n) Md(4)$.

Now $d(V_t)$ agrees with $D_t$ up to a unit for odd $p$, and up to a factor 1 or 5 for $p=2$. We choose $det U_t$, respectively $H$ or $E$, and obtain $d(V_t)=D_t$ for all $p divides 2r n Delta$.

_Hasse symbols._ Put $sigma_t=product_p c_p (V_t)$. For odd $p$ the whole space $V_0 perp V_F perp V_a perp V_b$ has symbol 1, since it contains a unimodular lattice. For $p=2$ it is $ang(u_1\,...\,u_N)$ with units $u_i$, $sum u_i equiv N$ and $product u_i equiv 1 Md(8)$. Then the number $k$ of the $u_i equiv 3 Md(4)$ is divisible by 4, and the symbol is $(-1)^(k(k-1)\/2)=1$. The mixed symbols of $N,D_F,D_a,D_b$ have product 1 by reciprocity. Hence $sigma_F sigma_a sigma_b=1$. A switch of $t,t'$ changes the signs of $sigma_t$ and $sigma_(t')$; the third sign and all determinants stay. Switches exist for $a,b$ at any prime $p divides Delta$, and $Delta>=2$; and for $F,a$ or $F,b$ at any prime $p divides r$. So at most two switches make all $sigma_t=1$, and Lemma 1 gives a cover lattice. In each $V_t$ we need at most $1+1+4+4+2=12$ dimensions: for the kernel, the exceptional summand, the toggles, the switches and the rest.

_Small multiplicities._ Let some $m_t<=11$. If $t=F$, then $n<=12$. Otherwise put $beta=|b|$, so that $n=a beta+1$, and $m_a$, $m_b$ are $(r-1)x(x y+1)\/(x+y)$ with $(x,y)=(beta,a)$, $(a,beta)$. Here $beta=1$ is impossible, since $r c>0$. If $x=a=1$, then $r c=2(n-2)$, and $(r-1)c<=n-2$ gives $c=n-2$, $r=2$. This is the graph $K_(n,n)$ minus a perfect matching, which exists. For $x=2$ we get $m=(r-1)(4-6\/(y+2))$, so $r<=6$, $y+2$ divides $6(r-1)$, and $n<=57$. For $x=3$ we get $m=(r-1)(9-24\/(y+3))$, so $r<=4$, $y+3$ divides $24(r-1)$, and $n<=208$. For $x>=4$ we have $m>=x$ and $y(x^2-11)<=10x$, which gives $n<=33$. All 792 admissible parameter sets with $n<=208$ were checked by machine (Section 7): for each of them that is not excluded by Theorem 1 the program constructs the numbers $D_t$ and the local lattices. $square$

#sec[7. Checks]
The program #run[check/two_squares.py] (Python 3, standard library, exact arithmetic) does not use the proof. For given $(n,r,c)$ it searches for $D_F,D_a,D_b$ and for local lattices built from kernels and glued pieces. Then it verifies the result from scratch with explicit matrices: unimodularity, invariance, self-adjointness, the multiplication rules, $j$, the parities, determinants, Hasse symbols and the product formula. If it finds nothing, it shows that the necessary local conditions have no common solution. The outcome agrees with Theorems 1 and 2 in all cases tested:

#table(columns:(1fr,auto,auto,auto),head([Parameter sets],[Number],[Lattice built],[Excluded]),
 [$n<=1300$, usual conditions; the excluded ones are those of @pk[Table 2]], [5938], [5837], [101],
 [$n<=4000$, usual conditions], [18130], [17854], [276],
 [all admissible, $n<=208$], [792], [773], [19],
 [random admissible, $n<=8.4 dot 10^6$], [400], [379], [21])

In the run up to 1300 it also rejects all 297 deliberately corrupted certificates, and it builds a lattice for all 1512 parameter sets with $n<=1300$ for which covers are known from $K_(n,n)$ minus a perfect matching, from Mathon's construction, and from the covers of Thas and Somma with $n=q^(2d)$ and their quotients.

#v(4pt)
#text(size:9pt,fill:grey)[The result, the proof and the program were developed with the AI system Claude Opus 5.6 (Anthropic). A reader model of another family checked the proofs. No human referee has read the note yet.]

#v(6pt)
#set text(size:9pt)
#bibliography("refs.yml",title:text(font:sans,size:12.5pt,fill:dark)[References],style:"ieee")
