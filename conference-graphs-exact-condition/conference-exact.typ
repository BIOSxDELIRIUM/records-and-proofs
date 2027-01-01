#set document(title: "Conference graphs and sums of two squares: the classical condition is exact", author: "BIOS × Delirium Research Lab")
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
    Conference graphs and sums of two squares #h(1fr) Working paper #h(7pt) / #h(7pt)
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




#label[ALGEBRAIC GRAPH THEORY   /   CONFERENCE MATRICES]
#v(6pt)
#text(size:23pt,fill:dark,weight:"semibold")[Conference graphs and sums of two squares: the classical condition is exact]
#v(2pt)
#text(size:13pt,fill:grey)[Every open entry in Brouwer's table admits an SRG lattice]
#v(8pt)
A conference graph on $v$ vertices, or a symmetric conference matrix of order $v+1$, can exist only if $v$ is a sum of two squares. For 63 values of $v$ up to 1300 that satisfy this condition no graph is known; the smallest is 145. For nonsquare $v>=13$ with $v equiv 1 thick (mod 4)$, the sum-of-two-squares condition suffices for the existence of an SRG lattice as defined in Section 1. This is a positive definite unimodular lattice of rank $v$ with an operator that satisfies the identity and both parity conditions of the adjacency matrix. Together with @reach, where the parameters with integral eigenvalues are treated, for every open entry of Brouwer's table, which goes up to 1300 vertices, there is such a lattice. This does not say that the graphs exist.

#sec[1. Results]
Let $v=4mu+1$ and $k=2mu$. A _conference graph_ is a strongly regular graph with parameters $(v,k,mu-1,mu)$. Its adjacency matrix satisfies
$ A^2+A-mu I=mu J, quad A bold(1)=k bold(1). $
On $bold(1)^perp$ the eigenvalues are $(-1 plus.minus sqrt(v))\/2$. If $v$ is a square, they are integers and the results of @reach apply. So let $v$ not be a square. As in @reach we define an _SRG lattice_ for these parameters as a positive definite integral unimodular lattice $L$ of rank $v$ with a self-adjoint endomorphism $A$ and a primitive vector $j$, $j dot j=v$, $A j=k j$, such that for all $x in L$
$ A^2 x+A x-mu x=mu (x dot j) j, quad x dot x equiv x dot j, quad x dot A x equiv 0 quad (mod 2). quad quad (1) $
A conference graph gives $L=ZZ^v$, $j=bold(1)$. Conversely, an SRG lattice with $L tilde.equiv ZZ^v$ comes from a graph, with the proof in @reach[Section 1].

#theorem([Theorem 1.])[Let $v equiv 1 thick (mod 4)$, $v>=13$, not be a square. An SRG lattice for the parameters $(v,(v-1)\/2,(v-5)\/4,(v-1)\/4)$ exists if and only if $v$ is a sum of two squares.]

That a conference graph requires a sum of two squares is classical @belevitch @lintseidel. New to our knowledge is the converse for lattices.

*Brouwer's table.* On 1 January 2027 the table @btab contains 307 parameter sets with irrational eigenvalues and $v<=1300$, all of conference type: for 114 a graph exists, 130 are impossible because $v$ is not a sum of two squares, and 63 are open. For the 1221 open pairs with integral eigenvalues SRG lattices were constructed in @reach. So every open entry of the table, 1221 pairs and these 63 parameter sets, has an SRG lattice. Arithmetic conditions that follow solely from the SRG lattice axioms give no further restriction. Arithmetic that uses the standard lattice $ZZ^v$ itself is not covered.

#sec[2. The form over a quadratic field]
Let $F=QQ(sqrt(v))$ and let $(L,A,j)$ be an SRG lattice. On $W=j^perp times.o QQ$ we have $(2A+1)^2=4mu+1=v$. So $W$ is a vector space over $F$ of dimension $m=2mu$, where $s=sqrt(v)$ acts as $2A+1$. Since $A$ is self-adjoint, there is a unique symmetric $F$-bilinear form $B$ on $W$ with
$ x dot y="Tr"_(F\/QQ) B(x,y). $
It is positive definite at both real places of $F$. Let $delta=det B$, modulo squares. Over $QQ$ the form on $W$ has the determinant $"disc"(F)^m N(delta)$, which is $N(delta)$ up to squares because $m$ is even. As $L$ is unimodular and $j dot j=v$, it follows that
$ N(delta) in v dot QQ^(*2). quad quad (2) $
Since $N(s)=-v$, the element $delta\/s=x+y s$ has the norm $x^2-v y^2=-t^2$ with $t in QQ^*$. So $v y^2=x^2+t^2$ with $y!=0$, and $v$ is a sum of two rational, hence of two integral squares. This proves one direction.

Conversely, a positive definite form $B$ on $F^m$ together with suitable local lattices gives an SRG lattice. We first choose $delta$.

#sec[3. The determinant]
Let $v=c^2 v_1$ with $v_1$ squarefree. If $v$ is a sum of two squares, so is $v_1$, and all prime divisors of $v_1$ are $equiv 1 thick (mod 4)$ because $v_1$ is odd. We write $v_1=a^2+b^2$ with $b$ even; then $a$ is odd and $gcd(a,b)=1$. As $c$ is odd, $v equiv v_1 thick (mod 8)$. Let $t=sqrt(v_1)$ and
$ delta=v_1+b t=t(t+b). $

#theorem([Lemma 2.])[(a) $delta$ is totally positive and $N(delta)=v_1 a^2$. (b) At a place over an odd prime $p divides.not v_1$ the valuation of $delta$ is even. (c) At the place over $p divides v_1$ we have $delta=t dot$ unit. (d) Let $frak(q)$ be a place over 2. Then $(-1)^mu delta$ is, modulo squares in $F_frak(q)$, congruent to 1 modulo 4. If $v equiv 1 thick (mod 8)$, the classes at the two places over 2 are equal. If $v equiv 5 thick (mod 8)$, $(-1)^mu delta$ is not a square at the place over 2.]
#proof[(a) $N(delta)=v_1^2-b^2 v_1=v_1 a^2>0$, and $delta$ has positive trace. (b) $t$ is a unit, and $N(t+b)=-a^2$. If $p divides a$, then $p divides.not 2b$, so only one place over $p$ divides $t+b$, and its exponent is $2 v_p (a)$. (c) $p divides.not b$ since $gcd(a,b)=1$.

(d) From $v_1=a^2+b^2$ we get $(t+a+b)^2=2(t+a)(t+b)$. So $delta$ is $t(t+a)\/2$ modulo squares.

Let $v_1 equiv 5 thick (mod 8)$. Then $mu$ is odd, $b equiv 2 thick (mod 4)$, and $F$ is unramified at 2 with ring of integers $ZZ_2[w]$, $w=(1+t)\/2$, $w^2=w+mu_1$, $mu_1=(v_1-1)\/4$. We choose the sign of $a$ such that $a=1+4z$. Then $(t+a)\/2=w+2z$, and modulo 4
$ -t(t+a)\/2=(1-2w)(w+2z) equiv -w-2mu_1+2z, quad (1+w)^2=1+mu_1+3w equiv 1+mu_1-w. $
These agree, because $mu_1=(a^2-1)\/4+(b\/2)^2 equiv 2z+1 thick (mod 4)$. So $-delta$ is a square modulo 4. It is not a square, since $N(-delta)=v_1 a^2 equiv 5 thick (mod 8)$ is not a square in $QQ_2$.

Let $v_1 equiv 1 thick (mod 8)$. Then $mu$ is even, 4 divides $b$, and $F times.o QQ_2=QQ_2 times QQ_2$, where $t$ becomes $t_0$ and $-t_0$ with $t_0^2=v_1 equiv a^2 thick (mod 16)$. We choose the sign of $a$ such that $t_0 equiv a thick (mod 8)$. At the first place $(t_0+a)\/2 equiv a thick (mod 4)$, and $t_0(t_0+a)\/2 equiv a^2 equiv 1 thick (mod 4)$. The product of the two images of $delta$ is $N(delta)=v_1 a^2$, a square in $QQ_2$. So the second image is in the same class.]

#sec[4. Local lattices]
We write down lattices over $ZZ_p$ on which (1) holds, and the form $B$ on the part $j^perp$.

*$p divides.not 2v$.* $L_p=ZZ_p j perp L'$, where $L'$ is a unimodular lattice over $O_p$. Here $O_p$ is the ring of integers of $F times.o QQ_p$. Since $F$ is unramified at $p$, a form is unimodular for $x dot y$ exactly if it is for $B$. The determinant can be any unit, and all Hasse symbols are 1.

*$p=2$.* $L_2=ZZ_2 j perp L'$, where $L'$ is a sum of planes over $O_2=ZZ_2[(1+s)\/2]$ with $B$ given by
$ H=mat(0,1;1,0) quad "or" quad E=mat(2,1;1,2rho), $
where $1-4rho$ is a unit that is not a square but is $equiv 1$ modulo 4. Since $B(x,x) in 2O_2$, both $x dot x$ and $x dot A x="Tr"((s-1)/2 B(x,x))$ are even. Also $k v$ is even. We have $(-1)^mu det B=1$ for $mu$ planes $H$, and $1-4rho$ up to squares if one of them is replaced by $E$, at each place over 2.

*Odd $p divides v$.* The _core_ is the lattice with basis $j,y,A y$, where $y dot j=1$, $y dot y=0$, $y dot A y=0$. Its other products follow from (1), and its Gram determinant is $-mu$, a unit since $4mu equiv -1$. The part of it orthogonal to $j$ is the $F$-line of $y'=y-j\/v$ with
$ B(y',y')=-(1+s)/(2v), quad quad "the class of" -2(1+s) "modulo squares". $
This follows from $y' dot y'=-1\/v$ and $y' dot A y'=-k\/v$. As $1+s equiv 1$ modulo every place over $p$, it is a square, and the class is that of $-2$. To the core we add $m-1$ lattices of rank 1 over $O_p$: if $p divides.not v_1$, $B=chevron.l eta chevron.r$ with units $eta$; if $p divides v_1$, $B=chevron.l epsilon\/t chevron.r$ with units $epsilon$. They are unimodular for $x dot y$, because the inverse different of $F$ at $p$ is $O_p$ or $t^(-1) O_p$. So for $p divides.not v_1$ the determinant can be any unit at each place over $p$, and for $p divides v_1$ it can be $t$ times any unit ($m-1$ is odd).

By Lemma 2 we can choose the lattices at all primes such that $det B=delta$. Since $v dot N(delta)=(c v_1 a)^2$, the determinant of $L_p$ is then a square, as for $ZZ_p^v$.

#sec[5. The product formula]
A positive definite form $B$ of dimension $m>=6$ over $F$ with determinant $delta$ and given local Hasse symbols equal to 1 at both real places and almost all finite places exists if and only if the product of the symbols is 1 @omeara[72:1]. At the real places and at the places over odd $p divides.not v_1$ they are 1, since in the second case $B$ is a sum of units.

*$p divides v_1$.* Here $B=chevron.l u chevron.r perp t^(-1) chevron.l epsilon_1,...,epsilon_(m-1) chevron.r$ with $u$ in the class of $-2$. As $p equiv 1 thick (mod 4)$, $(t,t)=(t,-1)=1$. So the Hasse symbol is
$ (-2,t)^(m-1) product_(i<j)(t,epsilon_i epsilon_j)=(-2,t)^(m-1)(t,product epsilon_i)^(m-2)=((-2)/p)=(2/p), $
because $m$ is even. The product over all $p divides v_1$ is the Jacobi symbol $(2\/v_1)$, which is 1 for $v_1 equiv 1$ and $-1$ for $v_1 equiv 5 thick (mod 8)$.

*$p=2$, $v_1 equiv 1 thick (mod 8)$.* By Lemma 2(d) the lattices at the two places over 2 have the same type. So the two symbols are equal, and their product is 1.

*$p=2$, $v_1 equiv 5 thick (mod 8)$.* There is one place, and $F_frak(q)$ is the unramified quadratic extension of $QQ_2$, where $(-1,-1)=1$. By Lemma 2(d) exactly one plane is of type $E$. The planes $H=chevron.l 1,-1 chevron.r$ have symbol 1 and together the determinant $(-1)^(mu-1)=1$. The form $E$ is $chevron.l 2,-2(1-4rho) chevron.r$ up to squares, and its symbol is $(2,-2(1-4rho))=(2,1-4rho)=-1$, because $1-4rho$ generates the unramified quadratic extension and 2 is a prime element. So the symbol at 2 is $-1$.

In both cases the product over all places is 1. So $B$ exists. Let $V=QQ j perp W$ with $W=F^m$, $x dot y="Tr" B(x,y)$ and $A=(s-1)\/2$ on $W$. The local lattices of Section 4 are lattices in $V times.o QQ_p$; for almost all $p$ we can take the localizations of one fixed $A$-stable lattice. Their intersection is an SRG lattice. This proves Theorem 1. $square$

#sec[6. Checks]
The program #run[check/conference.py] (Python 3, standard library, exact arithmetic, a few seconds) goes through nonsquare $v equiv 1 thick (mod 4)$ with $13<=v<=1300$. For the 176 values that are sums of two squares it checks Lemma 2 in the completions at 2 and the product formula with its own Hilbert symbols. For a sample of $v$, including values with square factors, it writes the lattices of Section 4 as integral matrices and checks (1) and unimodularity. Finally it takes the Paley graphs on 13, 17, 29, 37 and 41 vertices, computes the form $B$ of the actual graph, diagonalizes it over $F$, and finds the determinant (2), the types at 2 and the Hasse symbols exactly as in Sections 2 to 5.

#v(4pt)
#text(size:9pt,fill:grey)[The result, the proof and the program were developed with the AI system Claude Opus 5.6 (Anthropic). A reader model of another family checked them. No human referee has read the note yet.]

#v(6pt)
#set text(size:9pt)
#bibliography("refs.yml",title:text(font:sans,size:12.5pt,fill:dark)[References],style:"ieee")
