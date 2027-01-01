#set document(title: "One in h: sets whose h-fold sums miss an element", author: "BIOS × Delirium Research Lab")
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
    #text(weight:"bold",fill:dark)[BIOS × DELIRIUM] #h(5pt) / #h(5pt) Additive combinatorics
    #h(1fr) Research note #h(5pt) · #h(5pt) 1 January 2027
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    Sets whose $h$-fold sums miss an element #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10.3pt,lang:"en",fill:ink)
#set par(justify:true,leading:0.68em,spacing:0.9em)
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


#label[ADDITIVE COMBINATORICS   /   ABELIAN GROUPS]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[One in $h$]
#v(4pt)
#text(size:13pt,fill:dark)[Sets whose $h$-fold sums miss an element]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

How many residues modulo $n$ can we choose so that no $h$ of them, repetition allowed, add up to zero? For $n=40$ and $h=4$ the residues $1,2,...,9$ will do, because the sums of four of them lie between 4 and 36. Ten residues are too many. Bajnok conjectured the answer for all $n$ and $h$ (Conjecture F.5 of the book [1]), asked for a proof, in particular for $h=3$ (Problem F.7), and asked what happens in noncyclic groups (Problem F.15). We prove the conjecture. More generally, for every finite abelian group $G$ and every element $t$ we bound the size of a set whose $h$-fold sums miss $t$. The bound is exact for all cyclic groups, and for all groups in which the Sylow subgroups of $h G$ at the primes dividing $h$ are cyclic. For groups of order at most 200 and $t=0$ it is exact with six exceptions. We give the exact values for those, and for two infinite families in which the bound is not exact.

#align(center)[#block(height:52pt,width:400pt)[
  #let px(i)=i*9.6pt+8pt
  #place(dx:px(4)-4pt,dy:13pt,rect(width:px(36)-px(4)+8pt,height:14pt,fill:light,stroke:none,radius:3pt))
  #place(dx:px(0),dy:20pt,line(length:px(40)-px(0),stroke:0.6pt+linec))
  #for i in range(0,41) { place(dx:px(i)-2pt,dy:18pt,circle(radius:2pt,fill:if i>=1 and i<=9 {accent} else if i==0 or i==40 {white} else {linec},stroke:if i==0 or i==40 {1pt+dark} else {none})) }
  #for i in (0,4,9,36,40) { place(dx:px(i)-10pt,dy:30pt,box(width:20pt,align(center,text(size:8.5pt,fill:grey)[#i]))) }
]
#text(size:9.2pt,fill:grey)[Nine residues modulo 40. The sums of four of them fill the shaded interval and miss $0=40$.]]

#sec[1. The results]

All groups are finite, abelian and written additively, and $ZZ_n$ is the cyclic group of order $n$. For $A subset.eq G$ and #box($h>=1$) let $h A$ be the set of all sums $a_1+...+a_h$ with $a_i in A$, not necessarily distinct. For a group $Q$ and $t in Q$ let $N_Q (t)$ be the number of $x in Q$ with $h x=t$. It is either 0 or the order of $Q[h]={x in Q : h x=0}$.

If $t in.not h A$, then $A$ contains no $x$ with $h x=t$. Kneser's theorem says, roughly, that of the remaining elements we can take at most one in $h$, unless $A$ comes from a quotient of $G$. So let
$ W_t (G,h)=max_(L<=G) |L| ceil(([G:L]-N_(G\/L) (t+L))/h), $
where $L$ runs over all subgroups of $G$.

#theorem[Theorem 1.][Let $G$ be a finite abelian group, $t in G$, $h>=1$ and $A subset.eq G$. If $t in.not h A$, then $|A|<=W_t (G,h)$.]

#theorem[Theorem 2.][Suppose that for every prime $p$ dividing $h$ the Sylow $p$-subgroup of $h G$ is cyclic, or that #box($h=2$). Then for every $t in G$ there is a set $A$ with $t in.not h A$ and $|A|=W_t (G,h)$.]

Cyclic groups satisfy the condition. In $ZZ_d$ the equation $h x=t$ has $gcd(d,h)$ solutions if $gcd(d,h)$ divides $t$, and none otherwise.

#theorem[Corollary 3.][Let $n,h>=1$ and $t$ be integers. The largest set of residues modulo $n$ in which no $h$ elements, repetition allowed, add up to $t$ has
$ max_(d|n) n/d ceil((d-N_d (t))/h) $
elements, where $N_d (t)=gcd(d,h)$ if $gcd(d,h)$ divides $t$ and $N_d (t)=0$ otherwise. In particular, Conjecture F.5 of [1] is true for all $n$ and $h$.]

In [1] the conjecture is $tau(ZZ_n,h)=v_h (n,h)$ with $v_h (n,h)=max_(d|n) n/d (floor((d-1-gcd(d,h))/h)+1)$, and this is the case $t=0$. For $h=3$ and $t=0$ it gives the following. If $n$ has a prime divisor that is 2 modulo 3 and $p$ is the smallest one, the maximum is $(p+1)n\/(3p)$. Otherwise it is $floor((n-1)\/3)$.

Corollary 3 also proves Conjecture F.22 of [1] (Problem F.23): the largest set $A$ of residues modulo $n$ for which no expression $plus.minus a plus.minus b plus.minus c$ with $a,b,c in A$ is zero, where no element is used with both signs, has $v_3 (n,3)$ elements. The book contains sets of this size, and by Corollary 3 they cannot be larger, because $3A$ consists of such expressions.

*What was known.* The book [1] contains the lower bound $v_h (n,h)$ for cyclic groups and the exact values for prime $n$, for $gcd(n,h)=1$ (all groups), for $h=2$, and for elementary abelian groups (Finn). For $gcd(n,h)=1$ the question is the same as the largest $A$ with $h A!=G$. The related problem $k A inter l A=emptyset$ with $k>l>=1$ was solved for cyclic groups by Bajnok and Matzke [2] after work of Hamidoune and Plagne [3]; their formula contains an additional remainder term. This term would vanish for $l=0$ and leave $v_k (n,k)$, but the theorem and its proof do not cover this case. The abstract of a talk by Terkel [4] announces the maximum for $t=0$ in all cyclic groups and in infinitely many noncyclic ones. In a blog post of 2021 [5] he states Conjecture F.22 as a consequence of an unpublished result on sums without signs. We have not found a text with the proof.

*Where the bound is not exact.* The condition of Theorem 2 cannot be dropped. The table lists all pairs $(G,h)$ with $|G|<=200$ for which the maximum for $t=0$ is smaller than $W_0 (G,h)$.

#align(center)[#table(columns:(auto,auto,auto,auto),align:(left,center,center,center),
  head[$G$][$h$][$W_0 (G,h)$][largest set with $0 in.not h A$],
  [$ZZ_8 times ZZ_8$],[4],[12],[10],
  [$ZZ_9 times ZZ_9$],[3],[24],[22],
  [$ZZ_9 times ZZ_9$],[6],[12],[10],
  [$ZZ_2 times ZZ_8 times ZZ_8$],[4],[24],[20],
  [$ZZ_8 times ZZ_16$],[4],[28],[26],
  [$ZZ_9 times ZZ_18$],[6],[24],[20])]

For all other pairs with $|G|<=200$ the maximum $W_0 (G,h)$ is attained at a subgroup $L$ for which $G\/L$ satisfies the condition of Theorem 2, and then the bound is exact. Corollary 6 in Section 4 continues the first, second and fifth lines of the table to infinite families. In general, when $h>=3$ and $h G$ has a noncyclic Sylow $p$-subgroup for some $p|h$, we do not know the maximum.

#sec[2. Proof of Theorem 1]

We call a set _periodic_ if it is a union of cosets of a nonzero subgroup. Kneser's theorem [6] says that $|X+Y|>=|X|+|Y|-1$ if $X$ and $Y$ are nonempty and $X+Y$ is not periodic. If $h A$ is not periodic, then none of the sets $A,2A,...,h A$ is, because a period of $j A$ is also a period of $h A=j A+(h-j)A$. Hence for nonempty $A$
$ |j A|>=j(|A|-1)+1 quad (1<=j<=h) quad "if" h A "is not periodic". #h(2em) (1) $
We also use three simple facts.
$ |L| W_(t+L) (G\/L,h)<=W_t (G,h) quad "for every subgroup" L<=G, #h(2em) (2) $
because a quotient of $G\/L$ is a quotient of $G$. If $t=h y$, then $t in.not h A$ means the same as $0 in.not h(A-y)$, and
$ W_t (G,h)=W_0 (G,h) quad "for" t in h G, #h(2em) (3) $
because $h x=t$ and $h x=0$ have the same number of solutions in every quotient. Finally, if $L<=K$ are groups and $u in K$, then
$ |L| N_(K\/L) (u+L)>=N_K (u), #h(2em) (4) $
because a solution $x in K$ gives the solution $x+L$, and at most $|L|$ solutions give the same one.

We prove the theorem by induction on $n+h$, where $n=|G|$, for all $t$ at once. If $n=1$, then $A$ is empty. If $h=1$, then $|A|<=n-1=W_t (G,1)$. Let $n,h>=2$ and let $A$ be nonempty.

*Step 1: $h A$ is periodic.* Let $h A$ be a union of cosets of $L!=0$, and let $A'$ be the image of $A$ in $G\/L$. Then $t+L in.not h A'$, and by induction and (2) we have $|A|<=|L||A'|<=|L|W_(t+L) (G\/L,h)<=W_t (G,h)$.

*Step 2: $h A$ is not periodic.* By (1), $h(|A|-1)+1<=|h A|<=n-1$, so
$ h(|A|-1)<=n-2. #h(2em) (5) $
If $N_G (t)<=1$, then $|A|-1<(n-N_G (t))\/h$ and $|A|<=ceil((n-N_G (t))\/h)<=W_t (G,h)$. So let $N_G (t)>=2$. Then $t in h G$, and by (3) we may assume $t=0$. Let $m=N_G (0)=|G[h]|>=2$ and $W=W_0 (G,h)$, and suppose that $|A|>W$. For every $L$ we have
$ ceil(([G:L]-N_(G\/L) (0))/h)<=W/(|L|)<=(|A|-1)/(|L|)<([G:L])/h $
by (5). If $G\/L$ is cyclic of order $d$ and $g=gcd(d,h)$, then $N_(G\/L) (0)=g$, and $h ceil((d-g)\/h)$ is a multiple of $g$ that is at least $d-g$ and less than $d$. So it is equal to $d-g$, and
$ h "divides" d-gcd(d,h) quad "whenever" G "has a cyclic quotient of order" d. #h(2em) (6) $

*Step 3: the structure of $G$ and $h$.* Let $p$ be a prime that divides $n$ and $h$, let $p^b$ be the exact power of $p$ in $h$, and let $G_p$ be the Sylow $p$-subgroup of $G$. If $p^b G_p!=0$, then $G$ has a cyclic quotient of order $p^(b+1)$, and by (6) $h$ divides $p^b (p-1)$. So $h=p^b s$ with $s|p-1$, and $p$ is the largest prime divisor of $h$. Hence there is at most one prime $p|h$ with $p^b G_p!=0$.

Let $E$ be the sum of the groups $G_p$ over all $p|h$ with $p^b G_p=0$, and write $G=E plus.o G'$. Then $h E=0$. Suppose that $E!=0$. For $e in E$ let $A_e={x in G' : e+x in A}$. Since $h e=0$, we have $0 in.not h A_e$, so $|A_e|<=W_0 (G',h)$ by induction, and $|A|<=|E|W_0 (G',h)<=W$ by (2). This is a contradiction, so $E=0$. Since $m>=2$, some prime divisor of $h$ divides $n$. Therefore
$ h=p^b s, quad s|p-1, quad G=G_p plus.o R, quad gcd(|R|,h)=1, #h(2em) (7) $
where $p$ is the only common prime divisor of $n$ and $h$. If a prime $ell$ divides $|R|$, then (6) with $d=ell$ gives $h|ell-1$. So
$ "every prime divisor of" |R| "is" 1 "modulo" h. #h(2em) (8) $

#theorem[Lemma 4.][Assume (7) and (8), let $q=p^b$, let $K$ be a subgroup of $G$ and $u in p^(b-1)K$. Then $W_u (K,q)=(|K|-N_K (u))\/q$, where $N_K (u)$ is the number of $x in K$ with $q x=u$.]

#proof[Let $L<=K$, $Q=K\/L$ and $N=N_Q (u+L)$, the number of solutions of $q x=u+L$ in $Q$. Write $Q=Q_p plus.o Q'$ with $|Q_p|=p^c$ and $|Q'|$ prime to $p$. By (8), $|Q'|equiv 1$ modulo $q$. We show that $q$ divides $|Q|-N$.

If $q Q_p!=0$, then $Q_p$ has an element of order $p q$. So $q$ divides $|Q_p|$ and $|Q_p [q]|$, and $N$ is 0 or $|Q_p [q]|$. If $q Q_p=0$ and $N!=0$, then $N=p^c$ and $|Q|-N=p^c (|Q'|-1)$. Let $q Q_p=0$ and $N=0$. If $c<b$, then $p^(b-1)Q_p=0$ and $u+L in p^(b-1)Q=Q'=q Q$, so $N!=0$. Hence $c>=b$ and $q$ divides $|Q|$.

So the term of $L$ in $W_u (K,q)$ is $|L|(|Q|-N)\/q=(|K|-|L|N)\/q$. By (4) it is at most $(|K|-N_K (u))\/q$, and for $L=0$ it is equal to this.]

*Step 4: the case $s>1$.* Let $B=s A$. Then $q B=h A$ does not contain 0. By (1) and $|A|-1>=W>=(n-m)\/h$ we have $|B|>=s(|A|-1)+1>=(n-m)\/q+1$. Since $q<h$, the theorem holds for $(G,q)$ by induction. The number $s$ is prime to $n$, so $G[q]=G[h]$, and Lemma 4 with $K=G$ and $u=0$ gives $|B|<=(n-m)\/q$. This is a contradiction.

*Step 5: the case $s=1$.* Now $h=q=p^b$. Let $K$ be a subgroup of index $p$ that contains $R$, and let $X subset.eq G_p$ be a set of representatives of the cosets of $K$. For $x in X$ let $A_x={k in K : x+k in A}$. Then $-h x in.not h A_x$. Since $p x in K$, the element $-h x=-p^(b-1)(p x)$ lies in $p^(b-1)K$. By induction and Lemma 4, $|A_x|<=(|K|-N_K (-h x))\/h$. The sum of the numbers $N_K (-h x)$ over $x in X$ is the number of pairs $(x,k)$ with $h(x+k)=0$, which is $m$. Therefore $|A|<=(p|K|-m)\/h=(n-m)\/h<=W$. This contradiction proves Theorem 1. #h(1fr) $square$

#sec[3. Proof of Theorem 2]

If $h=1$, take $A=G without {t}$, which has $n-1=W_t (G,1)$ elements. Let $h=2$. The map $x |-> t-x$ has $N_G (t)$ fixed points, and $t in.not 2A$ means that $A$ contains no fixed point and at most one element of each pair ${x,t-x}$. So the maximum is $(n-N_G (t))\/2$. In the same way $|Q|-N_Q (t+L)$ is even for $Q=G\/L$, and by (4) the term of $L$ in $W_t (G,2)$ is at most $(n-N_G (t))\/2$.

Let $h>=3$. It is enough to find, for every quotient $Q=G\/L$, a set $C subset.eq Q$ with $t+L in.not h C$ and $|C|>=(|Q|-N_Q (t+L))\/h$, because the preimage of $C$ in $G$ has $|L||C|$ elements and $|C|$ is an integer. Let $u=t+L$.

*The case $u in.not h Q$.* Here $N_Q (u)=0$. For some prime $p$ and the exact power $p^b$ of $p$ in $h$ we have $u in.not p^b Q$. So there is a homomorphism of $Q$ onto a cyclic group of order $p^j$, $1<=j<=b$, that does not map $u$ to 0. Its kernel $C$ satisfies $h C subset.eq C$, so $u in.not h C$, and $|C|=|Q|\/p^j>=|Q|\/h$.

*The case $u in h Q$.* By a translation we may assume $u=0$. Write $Q$ as a direct sum of cyclic groups of prime power order. Let $E$ be the sum of those whose order divides $h$, let $D$ be the sum of the others whose order is not prime to $h$, and let $R$ be the sum of those whose order is prime to $h$. Since $h Q$ is a quotient of $h G$, for every prime $p|h$ there is at most one summand of $p$-power order in $D$. So $D$ is cyclic, $Q=E plus.o D plus.o R$, #box($h E=0$), and $N_Q (0)=|E|g$ with $g=gcd(|D|,h)$. It is enough to find $C subset.eq D plus.o R$ with
$ 0 in.not h C, quad |C|>=(|D||R|-g)/h, #h(2em) (9) $
because then the set $E+C$ has the required size and misses 0. We use induction on the number of cyclic summands of $R$.

If $R=0$, let $D=ZZ_d$. Choose $a$ with $h a equiv g$ modulo $d$, let $l=ceil((d-g)\/h)$ and $C={a,a+1,...,a+l-1}$. Modulo $d$, the sums of $h$ elements of $C$ lie in the interval from $g$ to $g+h(l-1)<d$. So they are not 0.

If $R!=0$, write $D plus.o R=ZZ_d plus.o K$, where $d$ is prime to $h$ and (9) holds for $K$ with a set $C_K$. If $h$ does not divide $d-1$, let $l=ceil((d-1)\/h)$. Then $h l>=d$. Choose $a$ with $h a equiv 1$ modulo $d$. The sums of $h$ elements of $I={a,...,a+l-1}$ lie in the interval from 1 to $1+h(l-1)<d$, and $C=I times K$ has $l|K|>=d|K|\/h$ elements. If $h$ divides $d-1$, let $j=(d-1)\/h$ and
$ C={1,...,j} times K quad union quad {0} times C_K. $
The sum of at least one and at most $h$ numbers from ${1,...,j}$ lies between 1 and $d-1$. So a sum of $h$ elements of $C$ can have first coordinate 0 only if all of them are in ${0} times C_K$, and then it is not zero. The size of $C$ is at least $j|K|+(|K|-g)\/h=(d|K|-g)\/h$. #h(1fr) $square$

#sec[4. Groups outside Theorem 2]

Let $T(G,h)$ be the largest size of a set $A subset.eq G$ with $0 in.not h A$. If $G=E plus.o G'$ and $h E=0$, then $T(G,h)=|E|T(G',h)$: the upper bound follows from the sets $A_e$ of Step 3, the lower bound from $E+A'$ with $A' subset.eq G'$. We also need the following remark.

#theorem[Proposition 5.][Let $h=q=p^b$, let (7) and (8) hold with $s=1$, and let $K$ be a subgroup of index $p$ in $G$ that contains $R$. Then $T(G,h)<=T(K,h)+(p-1)|K|\/h$.]

#proof[In Step 5, each coset $x+K$ different from $K$ contains at most $|K|\/h$ elements of $A$ by Theorem 1 and Lemma 4, and $K$ contains at most $T(K,h)$.]

So the difference $|G|\/h-T(G,h)$ does not decrease when we pass from $K$ to $G$, and one finite computation settles an infinite family.

#theorem[Corollary 6.][$T(ZZ_9 times ZZ_(3^a),3)=3^(a+1)-5$ for $a>=2$ and $T(ZZ_8 times ZZ_(2^a),4)=2^(a+1)-6$ for $a>=3$. The bound of Theorem 1 is $3^(a+1)-3$ and $2^(a+1)-4$.]

#proof[A complete search gives $T(ZZ_9 times ZZ_9,3)=22$ and $T(ZZ_8 times ZZ_8,4)=10$, and the upper bounds follow from Proposition 5. For the lower bounds let $k=3^(a-1)$ and
$ A=ZZ_9 times {1,...,k-1} union {1,2} times {0,k}. $
Three numbers from ${0,...,k}$ have a sum divisible by $3k$ only if all are 0 or all are $k$. Then the first coordinates are 1 or 2, and their sum is between 3 and 6. So $0 in.not 3A$, and $|A|=9(k-1)+4$. In the same way, for $k=2^(a-2)$ the set $ZZ_8 times {1,...,k-1} union {1} times {0,k}$ has $8(k-1)+2$ elements and its fourfold sums miss 0. The bound of Theorem 1 follows from Lemma 4.]

The remaining entries of the table are $T(ZZ_9 times ZZ_9,6)=10$, where ${2} times ZZ_9 union {(3,1)}$ is an example, and the two groups $ZZ_2 times ZZ_8 times ZZ_8$ and $ZZ_9 times ZZ_18 tilde.equiv ZZ_2 times ZZ_9 times ZZ_9$, which have a summand $ZZ_2$ that is killed by $h$.

The complete searches are short. For $h=3$ and $h=4$ we split $A$ into its parts in the cosets of $3G$ or $2G$. Theorem 1 bounds the size of each part, so in a larger set almost all parts would have the largest possible size. There are few such parts, and no combination of them misses 0. For $h=6$ every element of $A$ has order 9, one of them can be moved to $(1,0)$ by an automorphism, and a search through all sets with this element takes a few thousand steps. The comments in #run("check/exceptions.py") give the details. The program also searches $ZZ_8 times ZZ_16$ directly.

*A machine-checked proof.* Theorem 1, Corollary 3 and Conjecture F.5 in the form of [1] are also proved in Lean 4 with Mathlib, in the file #run("lean/OneInH.lean"). Kneser's theorem was not in Mathlib, so the file contains a proof of it after DeVos [7]. M. Bakšys and Y. Dillies had formalised the theorem in Lean before us, in 2023, in #link("https://github.com/YaelDillies/cam-combi/blob/594b4b3c02a4785834021938497bee6a77f1599c/LeanCamCombi/Kneser/Kneser.lean")[LeanCamCombi]. The proof depends only on the three standard axioms and was replayed with the independent checker nanoda. Theorem 2 for noncyclic groups is not formalised.

*Computer checks.* The programs need only Python. #run("check/missing.py") compares Theorems 1 and 2 with an exhaustive search for all groups of order from 2 to 20, all $t$ and $2<=h<=10$ (3168 cases). It tests the sets from the proof of Theorem 2 by definition for $t=0$ and 362 pairs $(G,h)$ with $2<=h<=12$ and noncyclic $G$ of order at most 48 that satisfy the condition of Theorem 2, tests the intervals of Corollary 3 for all $n,h<=36$ and all $t$, checks Conjecture F.22 by an exhaustive search for $n<=24$, and finds the list of pairs in the table among all $h>=3$ and all groups of order at most 200. (For $h>=|G|$ the maximum $W_0 (G,h)$ is always attained at a cyclic quotient.) The separate program #run("check/groups.cpp") does the same comparison for all groups of order at most 36, all $t$ and $2<=h<=12$.

#sec[References]
#set text(size:9.3pt)
#set par(justify:false)
#enum(numbering:"[1]",spacing:0.62em,
[B. Bajnok, _Additive Combinatorics: A Menu of Research Problems_, CRC Press, 2018; #link("https://arxiv.org/abs/1705.07444")[arXiv:1705.07444].],
[B. Bajnok, R. Matzke, The maximum size of $(k,l)$-sum-free sets in cyclic groups, _Bull. Aust. Math. Soc._ 99 (2019), 184–194; #link("https://arxiv.org/abs/1809.01767")[arXiv:1809.01767].],
[Y. O. Hamidoune, A. Plagne, A new critical pair theorem applied to sum-free sets in Abelian groups, _Comment. Math. Helv._ 79 (2004), 183–207.],
[J. Terkel, On maximum size zero-$h$-sum-free sets in cyclic groups, abstract of a talk, #link("https://math.camden.rutgers.edu/files/PUMC-2023-Program-and-Campus-Map.pdf")[Philadelphia Undergraduate Mathematics Conference], Rutgers University–Camden, 1 April 2023.],
[J. Terkel, Signed zero-sum-free sets and signed sum-free sets, #link("https://jacobterkel.github.io/addcomb2.html")[blog post], 29 June 2021.],
[M. Kneser, Abschätzung der asymptotischen Dichte von Summenmengen, _Math. Z._ 58 (1953), 459–484.],
[M. DeVos, A short proof of Kneser's addition theorem for abelian groups, 2013, #link("https://arxiv.org/abs/1303.3539")[arXiv:1303.3539].],
)
