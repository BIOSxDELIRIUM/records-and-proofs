#set document(title: "Diamonds and squares: two generators of a finite abelian group", author: "BIOS × Delirium Research Lab")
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
    #text(weight:"bold",fill:dark)[BIOS × DELIRIUM] #h(5pt) / #h(5pt) Number theory
    #h(1fr) Research note #h(5pt) · #h(5pt) 1 January 2027
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    Two generators of a finite abelian group #h(1fr) Working paper #h(7pt) / #h(7pt)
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
#text(size:25pt,fill:dark,weight:"semibold")[Diamonds and squares]
#v(4pt)
#text(size:13pt,fill:dark)[Two generators of a finite abelian group]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

Let $g$ and $h$ be two elements of a finite abelian group. The sums $x g+y h$ with integers $|x|+|y|<=s$ have coefficients $(x,y)$ that are the integer points of a diamond. If we turn the plane by 45 degrees, the diamond becomes a square, and questions about the sums become questions about a square and a lattice. We answer thirteen problems from Bajnok's book _Additive Combinatorics: A Menu of Research Problems_ [1]. Most of the answers follow from one short lemma about lattices whose index is close to $L^2$. Among them are the classification of the groups of rank two in which every element is such a sum, the list of all groups in which the largest set without short relations has one element, and the exact order from which a cyclic group contains a pair with $4r$ different signed sums of $r$ terms. We also prove a conjecture of Day on triples and find the largest noncyclic group with two generators and directed diameter at most $s$ for all $s>=2$, a question that was left open in [2].

#align(center)[#block(height:112pt,width:330pt)[
  #let dot(x,y,c,r)=place(dx:x*1pt-r,dy:y*1pt-r,circle(radius:r,fill:c,stroke:none))
  #place(dx:0pt,dy:0pt,polygon(fill:light,stroke:0.8pt+accent,(56pt,4pt),(108pt,56pt),(56pt,108pt),(4pt,56pt)))
  #for x in range(-3,4) { for y in range(-3,4) { dot(56+14*x,56+14*y,if calc.abs(x)+calc.abs(y)<=3 {dark} else {linec},1.9pt) } }
  #place(dx:137pt,dy:48pt,text(size:17pt,fill:grey)[$arrow.r.long$])
  #place(dx:139pt,dy:36pt,text(size:9pt,fill:grey)[$T$])
  #place(dx:209pt,dy:5pt,rect(width:102pt,height:102pt,fill:light,stroke:0.8pt+accent))
  #for u in range(-3,4) { for v in range(-3,4) { dot(260+14*u,56+14*v,if calc.even(u+v) {if calc.odd(u) {dark} else {dark}} else {linec},1.9pt) } }
]
#text(size:9.2pt,fill:grey)[The diamond $|x|+|y|<=3$ and its image under $T(x,y)=(x+y,x-y)$: every second point of a square.]]

#sec[1. The results]

All groups are finite, abelian and written additively, $ZZ_n$ is the cyclic group of order $n$, and $|x|+|y|$ is called the _length_ of $(x,y) in ZZ^2$. The numbers of problems and conjectures refer to [1].

#theorem[Theorem 1 (Problems B.60, B.61, B.62).][Let $q>=2$ and $k,s>=1$. The group $ZZ_q times ZZ_(q k)$ contains two elements $g,h$ such that every element is a sum $x g+y h$ with $|x|+|y|<=s$ if and only if one of the following holds.

(i) $q$ is odd, $q$ divides $s+1$, and $k<=2t^2+2t+1$ for $t=(s+1)\/q-1$.

(ii) $q$ is even or does not divide $s+1$, and for $L=floor((2s+1)\/q)$ the number $Delta=L^2-2k$ is not negative and satisfies at least one of the conditions: $L$ is odd; $Delta>=L$; 4 divides both $L$ and $Delta$; $L equiv 2$ (mod 4) and 8 divides $Delta$.]

Every group of rank two has this form. For $q=3$ in case (ii) we have $L=floor((2s+1)\/3)$, for $q=4$ we have $L=floor(s\/2)$, and for the groups $ZZ_q^2$ the condition is $q<=2floor(s\/2)+1$. For $q=2$ Theorem 1 was conjectured by Bajnok and Beatty [2, Conjecture 4.1], and Ma and Zhang [3] proved it in November 2026. Their Lemma 3 is the case of coverings in our Lemma 7. They also give upper bounds for $k$ for every $q$, and for $s>=3$ they find the largest order of a noncyclic group with such a pair [3, Corollary 10], which was Conjecture 1.6 in [2].

If only sums with $x,y>=0$ are allowed, we get the diameter of a directed Cayley graph. Here the largest order of a noncyclic group was known for $s equiv 1$ (mod 3), $s>=4$ [4], and the other cases were described as open in [2, p. 2].

#theorem[Theorem 2.][Let $s>=2$ and $m=s+2$. The largest order of a noncyclic group that contains two elements $g,h$ such that every element is a sum $x g+y h$ with integers $x,y>=0$ and $x+y<=s$ is
$ m^2/3 quad "if" 3 "divides" m, quad quad (m^2-p^2)/3 quad "if" m "is composite and not divisible by" 3, $
$ (m-1)^2/3 quad "if" m equiv 1 "(mod 3) is prime", quad quad ((m-1)^2-4)/3 quad "if" m equiv 2 "(mod 3) is prime", $
where $p$ is the smallest prime divisor of $m$.]

This follows quickly from two known facts: the largest order of a cyclic group [5], and the relation between the diameters for a lattice and for its multiples, which Aguiló, Miralles and Zaragozá [6] use for their extensions and quotients of digraphs.

Let $t>=1$. A set $A$ in a group is _$t$-independent_ if $sum_(a in A) x_a a=0$ with integers $x_a$ and $sum|x_a|<=t$ is possible only if all $x_a$ are 0. For integers $k,u>=1$ let $I(k,u)$ be the following condition: if $u=2s$ is even, then $k>=2s^2+2s+1$; if $u=2c-1$ is odd, then $k=2c^2+j$ with an integer $j>=0$ that satisfies at least one of the conditions: $j>=c$; 4 divides $j$; $c$ and $j$ are both even. Moreover, let $I(k,0)$ be always true.

#theorem[Theorem 3 (Problems F.47, F.51, F.60).][Let $G$ be a group with the invariant factors $n_1|n_2|dots|n_r$, let $e=n_r$, and $f=n_(r-1)$ or $f=1$ if $G$ is cyclic. Let $t>=2$. The largest $t$-independent set in $G$ has exactly one element if and only if $e>t$ and $I(e\/q,floor(t\/q))$ is false for all divisors $q$ of $f$.]

For the cyclic group $ZZ_n$ and $t=2c-1>=3$ this means that $2c<=n<2c^2$, or that $n=2c^2+j$ with $0<=j<c$, where $j$ is not divisible by 4, and not even if $c$ is even. For $t=5$ these are $n=6,dots,17,19,20$. If $c>=3$ is odd, then $ZZ_n$ contains a $t$-independent pair for $n=2c^2$ and $n=2c^2+2c$, but not for $n=2c^2+2$. So for $t equiv 1$ (mod 4), $t>=5$, the size of the largest $t$-independent set in $ZZ_n$ is not a monotone function of the even number $n$.

#theorem[Theorem 4 (Problems C.52, A.18).][Let $r>=1$ and $L=r+1$. The group $ZZ_n$ contains two different elements $g,h$ for which the $4r$ sums $x g+y h$ with $|x|+|y|=r$ are all different if and only if $n>=L^2$ and at least one of the following holds: $n$ is odd; $L$ is odd; $n>=L^2+L$.]

So such a pair exists for all $n>=(r+1)^2$ if $r$ is even, and for all $n>=r^2+3r+1$ if $r$ is odd, and these bounds are best possible. The known bound was $2r^2+1$ for $r>=2$. For $r>=2$ and $4r<=n<(r+1)^2$ no pair in $ZZ_n$ has $min(n,4r)$ different sums of this kind. This is an infinite family for Problem A.18.

#theorem[Theorem 5 (Conjecture C.53, Problem C.54).][Let $r>=1$, let $b$ be the smallest even integer with $b>=r$, and let $n>=2r^3+2r^2+2r+1$. Then the $4r^2+2$ sums $x+y b+z(r^2+r+1)$ with $|x|+|y|+|z|=r$ are different modulo $n$.]

Day had conjectured that some triple has this property if $n>=2r^3+2r^2+8r+1$.

A group with a pair such that the sums with $|x|+|y|<=s$ represent every element exactly once has the order $2s^2+2s+1$. Such a pair is called _perfect_. The next theorem describes the perfect pairs and the analogous extreme case for an odd bound on the length.

#theorem[Theorem 6 (Problems B.47, F.64, F.65).][(a) Let $s>=1$. If a group $G$ of order $2s^2+2s+1$ contains a perfect pair, then $G$ is cyclic, and the perfect pairs are the sets ${g,(2s+1)g}$, where $g$ generates $G$. They are also the $2s$-independent pairs in the groups of this order.

(b) Let $c>=2$. In a group $G$ of order $2c^2$, which is the smallest possible order, the $(2c-1)$-independent pairs are the sets ${g,h}$ that generate $G$ and for which $g-h$ or $g+h$ has order $c$. The groups with such pairs are $ZZ_d times ZZ_(2c^2\/d)$ for the divisors $d$ of $c$.]

Bajnok and Beatty conjectured that every perfect set with two elements has the form ${d s,d(s+1)}$ [2, Conjecture 1.10], which is the same as (a) if $d$ is a unit modulo $2s^2+2s+1$. (In [2] $d$ is taken from $ZZ_(2s+1)$, which has to be corrected, see [3].) Chen, Huang and Luo [7] showed that for $s>=2$ there are no perfect sets with more than two elements. So the corrected conjecture is true. In the language of coding theory (a) is the classification of the linear perfect codes in the plane for the Lee metric. These codes go back to Golomb and Welch [8], and Qureshi and Costa [9] proved in 2013 that there are no others. So (a) is a known result in other words, and we include a short proof. For $c>=3$ and $d>1$ the pairs in (b) are examples for Problem F.67.

#sec[2. Squares and lattices]

A _lattice_ is a subgroup $M subset ZZ^2$ of finite index $[ZZ^2:M]$. For $L>=1$ let $S_L={0,1,dots,L-1}^2$.

#theorem[Lemma 7.][Let $M$ be a lattice of index $N$ with $|N-L^2|<L$. Suppose that $N<=L^2$ and $S_L$ meets every coset of $M$, or that $N>=L^2$ and every coset of $M$ contains at most one point of $S_L$. Then there are integers $u,v$ with $|u|,|v|<L$ such that $(L,u)$ and $(v,L)$ form a basis of $M$. In particular $N=L^2-u v$.]

#proof[First we show that $M$ contains a vector $(L,u)$ with $|u|<L$.

Let $N<=L^2$. If we keep one point of $S_L$ in every coset, we have to remove $L^2-N<L$ points. If $M$ contained a vector $(0,y)$ with $0<y<L$, then $(x,0)$ and $(x,y)$ would be in the same coset for all $x$, and at least $L$ points would have to be removed. So the points $(L-1,y)$ with $0<=y<L$ are in different cosets. Let $(x_y,z_y) in S_L$ be a point in the coset of $(L,y)$. If $x_y>0$, then $(x_y-1,z_y)$ and $(L-1,y)$ are different points of $S_L$ in the same coset. This happens for at most $L^2-N<L$ values of $y$. So $x_y=0$ for some $y$, and $(L,y-z_y) in M$.

Let $N>=L^2$. The points $(L,y)$ with $0<=y<L$ are in different cosets, since their differences are differences of points of $S_L$. Only $N-L^2<L$ cosets do not meet $S_L$. So for some $y$ there is a point $(x,z) in S_L$ in the coset of $(L,y)$, and $(L-x,y-z) in M$. If $x>0$, then this vector is a difference of two points of $S_L$, a contradiction. So $x=0$ and $(L,y-z) in M$.

By symmetry $M$ contains a vector $(v,L)$ with $|v|<L$. The determinant $D=L^2-u v$ of the two vectors is a multiple of $N$, and $0<D<=L^2+(L-1)^2<2(L^2-L+1)<=2N$. So $D=N$, and the vectors form a basis.]

A pair of elements $g,h$ of a group defines the lattice $R={(x,y):x g+y h=0}$ of its relations, and $ZZ^2\/R$ is isomorphic to the group generated by $g$ and $h$. Conversely, for every lattice $R$ the images of $(1,0)$ and $(0,1)$ generate $ZZ^2\/R$. We call a lattice _primitive_ if it is not contained in $p ZZ^2$ for any prime $p$, that is, if $ZZ^2\/R$ is cyclic. Every lattice has the form $q Lambda$ with a primitive lattice $Lambda$. If $k$ is the index of $Lambda$, then $ZZ^2\/q Lambda$ is isomorphic to $ZZ_q times ZZ_(q k)$.

Let $T(x,y)=(x+y,x-y)$. This map is a bijection of $ZZ^2$ onto $P={(u,v):u equiv v "(mod 2)"}$, and $|x|+|y|=max(|x+y|,|x-y|)$. So diamonds become squares. If $Lambda$ has index $k$, then $T(Lambda)$ has index $2k$.

#theorem[Lemma 8.][Let $L=2c$ and let $M=T(Lambda)$ have a basis $(L,u),(v,L)$. Then $u$ and $v$ are even. If $c$ is odd and $Lambda$ is primitive, then 8 divides $u v$.]

#proof[$M$ is a subset of $P$, so $u$ and $v$ are even. The lattice $Lambda$ is generated by $(c+u\/2,c-u\/2)$ and $(v\/2+c,v\/2-c)$. If $c,u\/2,v\/2$ are odd, then these four numbers are even and $Lambda subset 2ZZ^2$.]

#theorem[Lemma 9.][Let $c>=1$, let $i$ be an integer that is even, and divisible by 4 if $c$ is odd, and let $-2c^2<i$. Then the vectors $(2c,2)$ and $(-i,2c)$ generate a lattice $T(Lambda)$, where $Lambda$ is primitive and has index $2c^2+i$.]

#proof[The index of the lattice is $4c^2+2i$, and it is contained in $P$. We have $T(c+1,c-1)=(2c,2)$ and $T(c-i\/2,-c-i\/2)=(-i,2c)$. If $c$ is even, then $c+1$ and $c-1$ are coprime. If $c$ is odd, then the only common prime divisor of $c+1$ and $c-1$ is 2, and $c-i\/2$ is odd.]

#sec[3. Proof of Theorems 1 and 2]

*Theorem 1.* Let $G=ZZ_q times ZZ_(q k)$. By Section 2 we have to decide whether there is a primitive lattice $Lambda$ of index $k$ such that for every $(x,y) in ZZ^2$ there is a vector of $q Lambda$ at distance at most $s$, measured by length. We put $M=T(Lambda)$. The condition becomes: for every $(u,v) in P$ there is $(m,m') in M$ with
$ |u-q m|<=s, quad quad |v-q m'|<=s. quad quad (1) $
Let $2s+1=q L+r$ with $0<=r<q$. For given $u$ write $u+s=q i+e$ with $0<=e<q$. The integers $m$ with $|u-q m|<=s$ are $i,i-1,dots,i-L+1$ if $e>=r$, and these numbers and $i-L$ if $e<r$. Let $i',e'$ be the corresponding numbers for $v$. So (1) asks for a point of $M$ in a box which contains a square of $L times L$ integer points, and is equal to it if $e,e'>=r$.

_Case (i): $q$ is odd and divides $s+1$._ Then $r=q-1$ and $L=2t+1$ with $t=(s+1)\/q-1$. If $e=e'=q-1$, the condition $(u,v) in P$ means that $i equiv i'$ (mod 2), and the square in (1) has its centre $(i-t,i'-t)$ in $P$. Every centre in $P$ occurs. If $e$ or $e'$ is smaller, then the box contains two such squares with neighbouring centres, one of them in $P$. So (1) holds for all $(u,v)$ if and only if every point of $P$ has a point of $M$ at distance at most $t$ in both coordinates. We apply $T^(-1)$: every element of the cyclic group $ZZ^2\/Lambda$ is a sum of at most $t$ of the images of $(plus.minus 1,0),(0,plus.minus 1)$. There are $2t^2+2t+1$ points of length at most $t$, so $k<=2t^2+2t+1$. Conversely, let $k<=2t^2+2t+1$, and let $Lambda$ be the kernel of $(x,y) mapsto x t+y(t+1)$ modulo $k$, which is primitive. If $x t+y(t+1)=0$ in $ZZ$ and $|x|+|y|<=2t$, then $x=y=0$, because $(x,y)$ is a multiple of $(t+1,-t)$. So for the points of length at most $t$ the integers $x t+y(t+1)$ are different. They lie between $-t(t+1)$ and $t(t+1)$, so they are all integers in this interval, and they represent all residues modulo $k$.

_Case (ii): $q$ is even or does not divide $s+1$._ Given $i$ and $i'$ we can choose $e,e' in {r,dots,q-1}$ with $q i+e equiv q i'+e'$ (mod 2): if $q$ is even, we take $e=e'$, and if $q$ is odd, then $r<=q-2$, since $r=q-1$ would mean that $q$ divides $2(s+1)$. So all squares of $L times L$ integer points occur in (1), and the condition is that $S_L$ meets every coset of $M$. This implies $2k<=L^2$, so $L>=1$ and $Delta>=0$.

Let $w=L$ if $L$ is odd and $w=L-1$ if $L$ is even, and suppose that $2k<=L w$. This covers all cases with odd $L$ and the cases with $Delta>=L$. Let $M$ be generated by $(2k,0)$ and $(w,1)$. As $w$ is odd, $M subset P$, and $M=T(Lambda)$ for a primitive lattice $Lambda$, since $T^(-1)(w,1)=((w+1)\/2,(w-1)\/2)$ has coprime coordinates. Two points are in the same coset of $M$ if the values of $x-w y$ are congruent modulo $2k$. On $S_L$ these values fill an interval of $w(L-1)+L>=L w$ integers. So $S_L$ meets every coset.

Now let $L=2c$ be even and $0<=Delta<L$. If $S_L$ meets every coset of $M$, then by Lemma 7 with $N=2k$ there is a basis $(L,u),(v,L)$ with $u v=Delta$, and Lemma 8 shows that 4 divides $Delta$, and that 8 divides $Delta$ if $c$ is odd. Conversely, let $Delta$ have this property, and take the lattice of Lemma 9 with $i=-Delta\/2$. It has the right index $2c^2-Delta\/2=k$, and $M$ contains $(L,2)$ and $c(L,2)-(Delta\/2,L)=(k,0)$. Any $L$ consecutive rows contain $c$ consecutive even rows $2j$, and there $M$ has the points $(j L+a k,2j)$ with $a in ZZ$. For $c$ consecutive values of $j$ the intervals from $j L$ to $j L+L-1$ cover $c L>=k$ consecutive integers. So every integer $z$ is congruent modulo $k$ to an integer in one of them, which means that one of the points above has its first coordinate between $z-L+1$ and $z$. Hence every square of $L times L$ integer points contains a point of $M$. #h(1fr) $square$

*Theorem 2.* Again we look for a primitive lattice $Lambda$ of index $k$, now such that for every $(u,v) in ZZ^2$ there is $(m,m') in Lambda$ with $u-q m>=0$, $v-q m'>=0$ and $(u-q m)+(v-q m')<=s$. Write $u=q i+e$ and $v=q i'+e'$ with $0<=e,e'<q$. Then the conditions are $i-m>=0$, $i'-m'>=0$ and $(i-m)+(i'-m')<=(s-e-e')\/q$. The strongest case is $e=e'=q-1$. So $ZZ_q times ZZ_(q k)$ has a pair as in the theorem if and only if there are $g,h in ZZ_k$, not necessarily different, that generate $ZZ_k$ and for which every element is a sum $x g+y h$ with $x,y>=0$ and $x+y<=R-2$, where $R=floor((s+2)\/q)$.

Let $K(R)$ be the largest $k$ with this property. Clearly $K(R)=0$ for $R<=1$, $K(2)=1$ and $K(3)=3$, and by the theorem of Morillo, Fiol and Fàbrega [5] (see [2, Theorem 1.3]) we have $K(R)=floor((R^2-1)\/3)$ for $R>=4$; pairs with $g=h$ or with $g=0$ represent at most $R-1$ elements and do not change this number. So we have to find the maximum of $q^2K(floor(m\/q))$ over $q>=2$. Since $K(R)=0$ for $R<=1$ and $K(floor(m\/2))>0$, we may assume $2<=q<=m\/2$, so $R=floor(m\/q)>=2$. Let $q R=m-rho$ with $0<=rho<q$. We have $q^2K(R)<=(q^2 R^2)\/3$, with equality only for $R=3$, and $q^2K(R)=(q^2R^2-q^2)\/3$ if $R$ is not divisible by 3.

If 3 divides $m$, then $q=m\/3$ gives $m^2\/3$, which is the upper bound. Here $m>=6$, so $q>=2$. Suppose that 3 does not divide $m$. For $rho=0$ we get $(m^2-q^2)\/3$, which is largest for the smallest divisor $q>=2$ with $q<m$. This is at least as large as $(m-1)^2\/3$, since $p^2<=m<=2m-1$. So the theorem holds if $m$ is composite. Let $m$ be prime. Then $rho>=1$. If $m equiv 1$ (mod 3), then $q=(m-1)\/3$ gives $(m-1)^2\/3$, which is the upper bound. If $m equiv 2$ (mod 3), then $m>=5$ is odd. For $rho=1$ the number $q R=m-1$ is not divisible by 3, and the best choice is $q=2$, which gives $((m-1)^2-4)\/3$. This is at least $(m-2)^2\/3$, the upper bound for $rho>=2$, since $2m>=7$. #h(1fr) $square$

#sec[4. Proof of Theorem 3]

#theorem[Lemma 10.][Let $k>=1$ and $u>=0$. There is a primitive lattice $Lambda$ of index $k$ without nonzero vectors of length at most $u$ if and only if $I(k,u)$ is true.]

#proof[For $u=0$ there is nothing to show. Let $u=2s>0$. If $Lambda$ has no nonzero vector of length at most $2s$, then the $2s^2+2s+1$ points of length at most $s$ are in different cosets, so $k>=2s^2+2s+1$. Conversely, for such $k$ let $Lambda$ be the kernel of $(x,y) mapsto x s+y(s+1)$ modulo $k$. For vectors of length at most $2s$ the absolute value of $x s+y(s+1)$ is at most $2s(s+1)<k$. So a vector in $Lambda$ of this length is a multiple of $(s+1,-s)$, which has length $2s+1$, and it is zero.

Let $u=2c-1$ and $L=2c$. If $Lambda$ has no nonzero vector of length at most $u$, then the lattice $M=T(Lambda)$ of index $2k$ contains no nonzero difference of two points of $S_L$. So $2k>=L^2$ and $k=2c^2+j$ with $j>=0$. If $j<c$, then Lemma 7 with $N=2k=L^2+2j$ gives a basis $(L,u'),(v',L)$ with $u'v'=-2j$, and by Lemma 8 the number $j$ is even, and it is divisible by 4 if $c$ is odd. So $I(k,u)$ is true. Conversely, if $j>=c$, we take the kernel of $(x,y) mapsto x c+y(c+1)$ modulo $k$. For vectors of length at most $2c-1$ the absolute value is at most $(2c-1)(c+1)=2c^2+c-1<k$, and we conclude as before. If $0<=j<c$ and $j$ is even, and divisible by 4 for odd $c$, we take the lattice of Lemma 9 with $i=j$. Let $(x,y)=alpha(L,2)+beta(-j,L)$ be a nonzero vector of $T(Lambda)$. If $alpha beta<0$ or $beta=0$, then $|x|=|alpha|L+|beta|j>=L$. Otherwise $|y|=2|alpha|+|beta|L>=L$. So $Lambda$ has no nonzero vector of length less than $L$.]

*Theorem 3.* The group $G$ has a $t$-independent set with one element if and only if $e>t$. We have to show that $G$ has a $t$-independent set with two elements if and only if $I(e\/q,floor(t\/q))$ is true for some divisor $q$ of $f$.

Let $q$ divide $f$ and suppose that the condition is true. By Lemma 10 there is a primitive lattice $Lambda$ of index $e\/q$ without nonzero vectors of length at most $floor(t\/q)$, so $q Lambda$ has no nonzero vectors of length at most $t$. The group $ZZ^2\/q Lambda tilde.equiv ZZ_q times ZZ_e$ is isomorphic to a subgroup of $G$, and the images of $(1,0)$ and $(0,1)$ form a $t$-independent pair. They are different because $(1,-1)$ has length $2<=t$.

Conversely, let ${g,h}$ be $t$-independent in $G$. The group generated by $g$ and $h$ is isomorphic to $ZZ_q times ZZ_l$, where $q$ divides $f$ and $l$, and $l$ divides $e$. Its relation lattice is $q Lambda$ with a primitive lattice $Lambda$ of index $l\/q$ that has no nonzero vectors of length at most $floor(t\/q)$. Let $Lambda$ be the kernel of $(x,y) mapsto x alpha+y beta$ modulo $l\/q$. By the Chinese remainder theorem we can choose $alpha$ and $beta$ in their residue classes such that $alpha equiv 1$ modulo all primes that divide $e\/q$ and do not divide $l\/q$. Then the kernel of $(x,y) mapsto x alpha+y beta$ modulo $e\/q$ is a primitive lattice of index $e\/q$ in $ZZ^2$ that is contained in $Lambda$, and it has no nonzero vectors of length at most $floor(t\/q)$ either. By Lemma 10 the condition $I(e\/q,floor(t\/q))$ is true. #h(1fr) $square$

#sec[5. Proof of Theorems 4, 5 and 6]

*Theorem 4.* For $|x|+|y|=r$ we put $i=(x+y+r)\/2$ and $j=(x-y+r)\/2$. These are integers, since $x+y equiv x-y equiv r$ (mod 2), and $(i,j)$ runs through the boundary points of the square $S_L={0,dots,r}^2$. We have
$ x g+y h=i(g+h)+j(g-h)-r g. $
If $|delta|,|epsilon|<=r$, then $(delta,epsilon)$ is the difference of two boundary points $(i,j)$ and $(i-delta,j-epsilon)$: take $i=r$ if $delta>=0$ and $i=0$ otherwise, and take $j=epsilon$ if $epsilon>=0$ and $j=r+epsilon$ otherwise. So the $4r$ sums are different if and only if the homomorphism $psi(i,j)=i(g+h)+j(g-h)$ from $ZZ^2$ to $ZZ_n$ is injective on the whole square $S_L$. In particular $n>=L^2$.

If $n$ or $L$ is odd and $n>=L^2$, we choose $g,h$ with $g+h=1$ and $g-h=L$. Then $psi(i,j)=i+j L$ takes the values $0,dots,L^2-1$. If $n$ and $L$ are even and $n>=L^2+L$, we choose $g=(L+2)\/2$ and $h=-L\/2$. Then $psi(i,j)=i+j(L+1)$, and the values on $S_L$ are different integers between 0 and $L^2+L-2$. In both cases $g!=h$.

Let $n$ and $L$ be even, $L^2<=n<L^2+L$, and suppose that $psi$ is injective on $S_L$. The image of $psi$ has at least $L^2>n\/2$ elements, so $psi$ is surjective, and its kernel $M$ has index $n$ and a cyclic quotient. The elements $g+h$ and $g-h$ of $ZZ_n$ have the same parity. They are not both even, so they are both odd, and $i+j$ is even for all $(i,j) in M$. By Lemma 7 there is a basis $(L,u),(v,L)$ of $M$. Here $u$ and $v$ are even, so $M subset 2ZZ^2$, and $ZZ^2\/M$ is not cyclic, a contradiction. #h(1fr) $square$

*Theorem 5.* Let $c=r^2+r+1$ and suppose that two of the sums are congruent modulo $n$. The difference of the two vectors is a nonzero vector $(x,y,z)$ with $|x|+|y|+|z|<=2r$, and this length is even, because both vectors have length $r$. As $|x+y b+z c|<=2r c<n$, we have $x+y b+z c=0$ in $ZZ$. We may assume $z<=0$.

If $z<=-2$, then $2c<=|z|c<=b(2r-|z|)<=(r+1)(2r-2)<2c$, a contradiction. If $z=0$, then $x=-y b$, and the length $(b+1)|y|$ is even and not zero. As $b+1$ is odd, $|y|>=2$ and the length is at least $2(r+1)$, a contradiction. So $z=-1$, $x+y b=c$, and $|x|+|y|$ is an odd number, at most $2r-1$. Since $c$ is odd and $b$ is even, $x$ is odd and $y$ is even.

Let $b=r$. If $y<=r$, then $|x|+|y|>=c-y r+|y|>=c-(r-1)r=2r+1$. If $y>=r+2$, then $|x|+|y|>=(y r-c)+y>=(r+1)(r+2)-c=2r+1$. Now let $r$ be odd and $b=r+1$. If $y<=r-1$, then $|x|+|y|>=c-y(r+1)+|y|>=c-r(r-1)=2r+1$. If $y>=r+1$, then $|x|+|y|>=y(r+1)-c+y>=(r+2)(r+1)-c=2r+1$. All cases contradict $|x|+|y|<=2r-1$. #h(1fr) $square$

*Theorem 6.* (a) Let $n=2s^2+2s+1$ and $L=2s+1$, so $2n=L^2+1$. In a group of order $n$ a pair is perfect if and only if the $n$ sums with $|x|+|y|<=s$ are different, that is, if the pair is $2s$-independent, since every vector of length at most $2s$ is a difference of two vectors of length at most $s$. Let ${g,h}$ be such a pair. It generates $G$, so $M=T(R)$ has index $2n$, and it contains no nonzero difference of two points of $S_L$. By Lemma 7 there is a basis $(L,u),(v,L)$ with $u v=-1$. If $u=1$, then $R$ contains $T^(-1)(L,1)=(s+1,s)$ and $T^(-1)(-1,L)=(s,-s-1)$, and the difference $(1,2s+1)$ gives $g=-(2s+1)h$. If $u=-1$, then $R$ contains $(s,s+1)$ and $(s+1,-s)$, and $(1,-2s-1)$ gives $g=(2s+1)h$. In both cases $G$ is generated by $h$. Put $iota=2s+1$. As $iota^2=2n-1$, multiplication by $iota$ is an automorphism of $G$ whose square is $-1$. In the first case $h=iota g$, in the second case $g=iota h$, so the pair has the form in the theorem.

Conversely, let $G$ be cyclic of order $n$ with a generator $g$, and $h=iota g$. The vectors $(s+1,s)$ and $(s,-s-1)$ are relations, because $s+1+s iota=n$ and $s-(s+1)iota=-n$. Their determinant is $-n$, so they generate $R$. They are orthogonal and have the same Euclidean length $sqrt(n)$. A combination with coefficients $alpha,beta$ has the Euclidean length $sqrt((alpha^2+beta^2)n)$. If $alpha^2+beta^2>=2$, this is at least $sqrt(2n)>2s$, and $|x|+|y|$ is not smaller than the Euclidean length. If $alpha^2+beta^2=1$, then $|x|+|y|=2s+1$. So the pair is $2s$-independent.

(b) Let $t=2c-1$ and $L=2c$. If a group contains a $t$-independent pair, then the index $2|H|$ of $T(R)$, where $H$ is the group generated by the pair, is at least $L^2$. So the order of the group is at least $2c^2$, and in a group $G$ of order $2c^2$ the pair generates $G$. By Lemma 7 there is a basis $(L,u),(v,L)$ of $T(R)$ with $u v=0$. If $v=0$, then $T^(-1)(0,L)=(c,-c)$ is a relation, so $c(g-h)=0$. If $u=0$, then $T^(-1)(L,0)=(c,c)$ is a relation, so $c(g+h)=0$. If we replace $h$ by $-h$ in the second case, we have $c w=0$ for $w=g-h$ in both cases. The quotient $G\/chevron.l w chevron.r$ is generated by the image of $g$. The vector $(L,u)$ or $(v,L)$ gives a relation of the form $(c+a)g+(c-a)h=0$ with an integer $a$, which means that $2c g=(c-a)w$. So the order of $G\/chevron.l w chevron.r$ is at most $2c$, and the order of $w$ is at least $c$. Hence it is $c$.

Conversely, let $g$ and $h$ generate $G$ and let $w=g-h$ have order $c$. For $w=g+h$ we replace $h$ by $-h$. The group $G\/chevron.l w chevron.r$ has order $2c$ and is generated by the image of $g$, so $2c g=b w$ for an integer $b$. So $(c,-c)$ and $(2c-b,b)$ are relations. Their determinant is $2c^2$, so they generate $R$, and $T(R)$ is generated by $(0,2c)$ and $(2c,2c-2b)$. Every nonzero combination has a coordinate of absolute value at least $2c$. So the pair is $(2c-1)$-independent.

It remains to find the groups. In the notation above $G$ is generated by $g$ and $w$, and the lattice of relations between $g$ and $w$ is generated by $(0,c)$ and $(2c,-b)$. The greatest common divisor of the four numbers is $d=gcd(b,c)$. So $G$ is isomorphic to $ZZ_d times ZZ_(2c^2\/d)$, and for every divisor $d$ of $c$ we can take $b=d$. #h(1fr) $square$

#sec[6. Verification]

The program `check/pairs.py` checks the lemma and all six theorems from the definitions in small ranges. For example, it compares Theorem 1 with all pairs of elements for $s<=4$ and with all lattices for $s<=8$, and Theorem 3 with all pairs in all abelian groups of order at most 48 for $t<=9$. Most of the proofs were found by a language model and checked and rewritten by a model of another family, which also added Theorem 2 and the formulation of Theorem 6.

#sec[References]

#set text(size:9.8pt)
#set par(spacing:0.62em)

[1] B. Bajnok, Additive Combinatorics: A Menu of Research Problems, CRC Press, 2018, #link("https://arxiv.org/abs/1705.07444")[arXiv:1705.07444v2].

[2] B. Bajnok, W. K. Beatty, On the diameter of undirected Cayley graphs of finite abelian groups, Combinatorics and Number Theory 14 (2025), 1–12, #link("https://arxiv.org/abs/2406.04045")[arXiv:2406.04045v1].

[3] H. Ma, W. Zhang, Bajnok–Beatty Conjectures 4.1 and 1.6: classification and extremal noncyclic order, 2026, #link("https://doi.org/10.5281/zenodo.23931731")[doi:10.5281/zenodo.23931731].

[4] M. A. Fiol, Comments on “Extremal Cayley digraphs of finite abelian groups”, Journal of Interconnection Networks 14 (2013), 1350016.

[5] P. Morillo, M. A. Fiol, J. Fàbrega, The diameter of directed graphs associated to plane tessellations, Ars Combinatoria 20A (1985), 17–27.

[6] F. Aguiló, A. Miralles, M. Zaragozá, Optimal extensions and quotients of 2-Cayley digraphs, 2015, #link("https://arxiv.org/abs/1505.06010")[arXiv:1505.06010].

[7] B. Chen, J. Huang, G. Luo, The Golomb–Welch conjecture for lattice tilings, 2026, #link("https://arxiv.org/abs/2610.33983")[arXiv:2610.33983].

[8] S. W. Golomb, L. R. Welch, Perfect codes in the Lee metric and the packing of polyominoes, SIAM Journal on Applied Mathematics 18 (1970), 302–317.

[9] C. M. Qureshi, S. I. R. Costa, Classificação dos códigos perfeitos bidimensionais na métrica de Lee, XXXI Simpósio Brasileiro de Telecomunicações, 2013, #link("https://doi.org/10.14209/sbrt.2013.176")[doi:10.14209/sbrt.2013.176].

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. It has not been reviewed by an outside mathematician.]
