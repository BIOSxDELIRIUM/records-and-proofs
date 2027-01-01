#set document(title: "Four out of fourteen: signed sums of distinct residues", author: "BIOS × Delirium Research Lab")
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
    Signed sums of distinct residues #h(1fr) Working paper #h(7pt) / #h(7pt)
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


#label[ADDITIVE COMBINATORICS   /   CYCLIC GROUPS]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[Four out of fourteen]
#v(4pt)
#text(size:13pt,fill:dark)[Signed sums of distinct residues]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

Take any fourteen residues modulo 17. Among them there are always four whose sixteen subset sums are different. Bajnok conjectured that this fails even for some sets of fifteen residues (Conjecture F.190 of the book [1]). We give a short proof of the first statement, so the conjecture is false, and we find exactly when it fails at the largest dimension for the moduli $2^k+1$ and $2^k+3$. We also answer two other questions of the same section of [1]: the largest set of residues modulo a prime without a zero sum $plus.minus a plus.minus b plus.minus c$ of three different elements, and the same question for $h$ different elements modulo an even number when $h$ is large and odd.

#align(center)[#block(height:66pt,width:340pt)[
  #let px(i)=24pt+i*38pt
  #for (r,row) in ((1,2,4,8),(3,6,5,7)).enumerate() { for (i,x) in row.enumerate() { place(dx:px(i)+r*168pt-14pt,dy:6pt,rect(width:30pt,height:44pt,radius:4pt,fill:if r==0 {light} else {rgb("#eef2f6")},stroke:0.6pt+(if r==0 {accent} else {grey}),inset:0pt)[#align(center+horizon)[#stack(spacing:6pt,text(size:10pt,fill:dark)[#x],text(size:10pt,fill:dark)[#(17-x)])]]) } }
]
#text(size:9.2pt,fill:grey)[The sixteen nonzero residues modulo 17 in pairs $x,-x$. One residue from each pair of a block gives a set with sixteen different subset sums.]]

#sec[1. The results]

Let $A$ be a set of residues modulo $n$. A _signed sum of $h$ different elements_ of $A$ is a sum $plus.minus a_1 plus.minus a_2 plus.minus ... plus.minus a_h$ with different $a_1,...,a_h in A$. A set is _dissociated_ if none of the signed sums of its different elements is zero for any $h>=1$. This means that its subset sums are all different. The _dimension_ of $A$ is the largest size of a dissociated subset of $A$, and $dim(ZZ_n,m)$ is the smallest dimension of a set of $m$ residues modulo $n$. Conjecture F.190 of [1] says that $dim(ZZ_n,m)=floor(log_2 m)$ for all $m<=n$, and Problem F.191 asks for a proof or a disproof.

#theorem[Theorem 1.][Every set of fourteen residues modulo 17 contains a dissociated set of four elements. So $dim(ZZ_17,14)=dim(ZZ_17,15)=4$, and Conjecture F.190 is false.]

#theorem[Theorem 2.][Let $k>=2$ and $N=2^k+1$ or $N=2^k+3$. Let $d$ be the smallest $i>0$ with $2^i equiv plus.minus 1$ modulo $N$, and let $b=phi(N)ceil(d\/k)\/(2d)$, where $phi$ is Euler's function. Then $dim(ZZ_N,m)=k$ if and only if $m>N-2b$. If $N=2^k+1$, then $dim(ZZ_N,N-2b)=k-1$.]

#theorem[Corollary.][For every $k>=4$ the conjecture fails for $n=2^k+1$ and for $n=2^k+3$ with $m=2^k-1$: the dimension is $k$ and not $k-1$.]

Let $tau(n,h)$ be the largest size of a set of residues modulo $n$ for which no signed sum of $h$ different elements is zero. In [1] this is $hat(tau)_(plus.minus)(ZZ_n,h)$.

#theorem[Theorem 3 (Problem F.158).][Let $p$ be a prime. Then $tau(p,3)=ceil(p\/3)$ for $p>=7$, and $tau(2,3)=tau(3,3)=2$, $tau(5,3)=3$.]

#theorem[Theorem 4 (Problem F.161).][Let $n$ be even and let $h$ be odd with $n\/2-1<=h<=n-1$. Then $tau(n,h)=max(n\/2,h)$, except that $tau(4,1)=3$.]

For even $n>=12$ and odd $h$ with $3<=h<=n\/2-2$ the book gives $tau(n,h)=n\/2$ (Theorem F.155). So $tau(n,h)$ is now known for all even $n>=12$ and all odd $h$. For $p>=7$ the book has the bounds $(p+1)\/3<=tau(p,3)<=(p+7)\/3$ with a lower bound of Collins (Corollary F.157).

#sec[2. Dissociated sets]

If we replace an element $x$ of a dissociated set by $-x$, the set of its subset sums is shifted by $-x$. So the new set is again dissociated. The same is true if we multiply all elements by a residue prime to $n$.

*Proof of Theorem 1.* The set ${1,2,4,8}$ is dissociated modulo 17, because its subset sums are $0,1,...,15$. Multiplication by 3 gives ${3,6,12,24}={3,6,-5,7}$. The sets ${1,2,4,8}$ and ${3,6,5,7}$ contain one element from each of the eight pairs ${x,-x}$ of nonzero residues. We call the four pairs of the first set a block, and the four pairs of the second set another block. If a set $A$ meets all four pairs of a block, it contains a dissociated set of four elements. To avoid this, $A$ must miss both residues of a pair in each of the two blocks. This takes four residues, but a set of fourteen residues misses only three. Five elements cannot be dissociated, because $2^5>17$. #h(1fr) $square$

*Proof of Theorem 2.* Since $2^(k+1)>N$, the dimension is never larger than $k$. By a theorem of Cambie, Gao, Kim and Liu [2, Theorem 1.5], a set of $k$ residues modulo $N$ is dissociated if and only if it is ${plus.minus lambda, plus.minus 2 lambda,..., plus.minus 2^(k-1) lambda}$ for some $lambda$ prime to $N$ and some choice of the signs. Consider the $phi(N)\/2$ pairs ${x,-x}$ with $x$ prime to $N$. Multiplication by 2 permutes them in cycles of length $d$. So a set $A$ has dimension $k$ if and only if it meets all of some $k$ consecutive pairs in one of the cycles.

To avoid this, $A$ must miss both residues of some pairs, and in every cycle each $k$ consecutive pairs must contain such a pair. For a cycle of length $d$ this takes at least $ceil(d\/k)$ pairs, and $ceil(d\/k)$ pairs are enough. There are $phi(N)\/(2d)$ cycles, so the smallest number of missing residues is $2b$. This proves the first statement.

Let $N=2^k+1$. Then $d=k$, and $b$ is the number of cycles. If $|A|=N-2b$ and $A$ has dimension less than $k$, then $A$ misses exactly one pair in each cycle. The other $k-1$ pairs of the cycle are consecutive, and $A$ contains $k-1$ elements of a dissociated set. #h(1fr) $square$

*Proof of the Corollary.* We have to show that $2^k-1>N-2b$, that is, $b>=2$ for $N=2^k+1$ and $b>=3$ for $N=2^k+3$. Let $N=2^k+1$. Then $b=phi(N)\/(2k)$. For $k=4,5,6,7$ the values of $phi(N)$ are $16,20,48,84$, and for $k>=8$ we have $phi(N)>=sqrt(N)>2^(k\/2)>=2k$ because $N$ is odd. Since $b$ is an integer and $phi(N)>2k$, it is at least 2. Now let $N=2^k+3$. We show that $d>2k$, which gives $b>=ceil(d\/k)>=3$. For $0<i<k$ we have $1<2^i<N-1$. Further, $2^(k+j) equiv -3 dot 2^j$ for $0<=j<k$. If this is $plus.minus 1$, then $N$ divides $3 dot 2^j plus.minus 1$, which is less than $2N$, so $3 dot 2^j=2^k+2$ or $3 dot 2^j=2^k+4$. The first equation means $3 dot 2^(j-1)=2^(k-1)+1$, which is odd, so $j=1$ and $k=2$. In the same way the second one gives $k=3$. Finally, $2^(2k) equiv 9$, and $N>=19$ does not divide 8 or 10. #h(1fr) $square$

#sec[3. Three different elements modulo a prime]

*Proof of Theorem 3.* For $p<=3$ the statement is clear. Let $p>=5$, $p=6k plus.minus 1$, and let $A$ be a set without a zero sum $plus.minus a plus.minus b plus.minus c$ of different elements. Let $B$ consist of the residues $plus.minus a$ with $a in A$, $a!=0$. Three different elements of $B$ never add up to zero: no two of them are opposite, because the third is not 0, so they come from three different elements of $A$. By the theorem of Dias da Silva and Hamidoune [3], a set of $|B|>=3$ residues modulo $p$ has at least $min(p,3|B|-8)$ sums of three different elements. So $3|B|-8<=p-1$, and since $|B|$ is even, $|B|<=2k+2$.

If $0 in A$, then $A$ contains no pair $x,-x$, so $|A|<=1+|B|\/2<=k+2$. This is at most $ceil(p\/3)$ for $p>=7$ and equal to 3 for $p=5$.

Let $0 in.not A$, and let $P$ be the set of all $x in A$ with $-x in A$. Then $x+y+z!=0$ for all $x,y,z in P$, equal or not. Indeed, three different elements are excluded by the choice of $A$, and $3x!=0$. If $2x+z=0$ with $z!=x$, then $x$, $-x$, $z=-2x$ are different elements of $A$, and $x-(-x)+z=0$, a contradiction. So $2P={x+y : x,y in P}$ and $P=-P$ have no common element. By the theorem of Cauchy and Davenport $2|P|-1+|P|<=p$, that is, $|P|<=(p+1)\/3$ if $P$ is not empty.

If $|A|=2k+2$, then $A=B=P$ and $2k+2<=(p+1)\/3<=2k+2\/3$, which is false. So $|A|<=2k+1$. This proves the upper bound for $p=6k+1$. Let $p=6k-1$ and $|A|=2k+1$. The $|B|\/2<=k+1$ pairs ${x,-x}$ that meet $A$ contain $|P|\/2<=k$ full ones, so $|A|=2k+1$ means $|P|=2k$ and $A=P union {x}$. Now $|2P|>=4k-1=p-|P|$, so $2P$ contains all residues outside $P$, and $x=y+z$ with $y,z in P$. If $y!=z$, then $x-y-z=0$. If $y=z$, then $x-y+(-y)=0$. In both cases three different elements of $A$ have a zero signed sum, a contradiction.

For the lower bound let first $p=6k-1$ and $A={2k,...,4k-1}$. Since $A=-A$, a signed sum of elements of $A$ is a sum of elements of $A$, and a sum of three elements lies between $6k=p+1$ and $12k-3=2p-1$. Let $p=6k+1$ and $A={2k} union P$ with $P={2k+1,...,4k}=-P$. Sums of three elements of $P$ lie between $6k+3$ and $12k=2p-2$. A signed sum with $plus.minus 2k$ is zero only if $2k$ or $-2k$ is a sum of two elements of $P$. These sums are the integers from $4k+2$ to $8k$, but $-2k equiv 4k+1$ and $2k equiv 8k+1$. For $p=5$ take ${0,1,2}$. #h(1fr) $square$

#sec[4. Many different elements modulo an even number]

*Proof of Theorem 4.* Let $n=2N$. Signs do not change the parity of a sum modulo $n$. So the set of the $N$ odd residues and every set of $h$ residues with an odd sum have no zero signed sum of $h$ different elements. Since $h<=n-1$, one of the sets ${0,...,h-1}$ and ${0,...,h-2,h}$ has an odd sum. This proves $tau(n,h)>=max(N,h)$. For $h=1$ we have $tau(n,1)=n-1$, which is 1 for $n=2$ and 3 for $n=4$.

For $N<=11$ the upper bound is the result of a complete search (see below). Let $N>=12$.

#theorem[Lemma.][Let $N>=12$, and let $B$ be a set of at least $N-1$ residues modulo $2N$ that contains an odd residue. Then every residue modulo $N$ is a subset sum of $B$.]

#proof[Let $S subset.eq ZZ_N$ be the set of the subset sums of $B$ modulo $N$, let $H$ be the largest subgroup with $S+H=S$, and let $r$ be its index. Suppose that $r>1$. We work in $ZZ_N\/H tilde.equiv ZZ_r$. The image of $S$ is the sum of the sets ${0,x}$, $x in B$, and it is not a union of cosets of a nonzero subgroup. Hence no partial sum $T$ of these sets is such a union, and $T+{0,x}$ is larger than $T$ whenever $x$ is not 0 in $ZZ_r$. So if at least $r-1$ elements of $B$ are not 0 in $ZZ_r$, the image of $S$ has at least $r$ elements and is the whole group $ZZ_r$, a contradiction.

If $r=2$, the odd element of $B$ is not 0 in $ZZ_2$. If $3<=r<=N\/2$, at most $2N\/r$ elements of $B$ are 0 in $ZZ_r$, and $N-1-2N\/r>=r-1$ because $N>=r^2\/(r-2)$: this is $N>=9$ for $r=3$, and for $r>=4$ we have $r^2\/(r-2)<=2r<=N$. The only other divisor is $r=N$. At least $N-3$ elements of $B$ are not 0 modulo $N$, and for each $y$ at most four elements of $B$ are $plus.minus y$ modulo $N$. So we can choose two disjoint pairs ${x,y}$ of nonzero elements with $x equiv.not plus.minus y$ modulo $N$. For such a pair ${0,x}+{0,y}$ has four elements, and by Kneser's theorem [4] adding it to a partial sum increases the size by at least 3. So $|S|>=1+3+3+(N-3-4)=N$, and again $S$ is the whole group.]

Now let $A$ be a set of $max(N,h)+1$ residues modulo $2N$. It contains even and odd residues. Suppose that we find $B subset.eq A$ with $|B|=h>=N-1$ and with a positive even number of odd elements. Then the sum $T$ of the elements of $B$ is even. By the Lemma some subset of $B$ has a sum that is $T\/2$ modulo $N$. If we change the signs of its elements, the sum of all elements of $B$ becomes $T-2 dot T\/2=0$ modulo $2N$.

Let $A$ have at least two odd elements. If $h>=N$, we remove from $A$ one element: an odd one if the number of odd elements is odd, and an even one otherwise. If $h=N-1$, then $N$ is even and we remove two elements: one of each parity if the number of odd elements is odd. Otherwise we remove two even elements, or two odd ones if there is only one even element. In the last case $A$ contains all $N$ odd residues. In all cases a positive even number of odd elements remains.

Let $A$ have only one odd element. Then $A$ contains all $N$ even residues, and $h$ is $N$ or $N-1$. If $h=N$, then $N$ is odd and the sum of all even residues is $N(N-1) equiv 0$ modulo $2N$. If $h=N-1$, then $N$ is even, and the sum of all even residues except $N$ is $N(N-2) equiv 0$ modulo $2N$. #h(1fr) $square$

#sec[5. Remarks and checks]

For $n<=24$ Conjecture F.190 is true except for $n=17$ and $n=19$ with $m=14,15$, for $n=22$ with $m=15$, and for $n=23$ with $m=14,15$. In these cases the dimension is 4. The moduli 22 and 23 do not belong to the two families of Theorem 2. Conjectures F.183 and F.185 of [1], on dissociated sets of $k$ residues modulo $2^k$, follow from another theorem of the same paper [2, Theorem 1.4]. Proposition F.154 of [1], $hat(tau)_(plus.minus)(G,4)<=floor(sqrt(2|G|))-1$, needs $|G|$ to be not too small: the signed sums of the four elements of ${0,1,2,4}$ are odd, so this set has no zero signed sum modulo 6, but the bound is 2.

The program #run("check/distinct.py") needs only Python. It computes $dim(ZZ_n,m)$ for all $n<=19$ from all subsets, confirms the cited theorem for $k<=5$ and the numbers $d$ and $b$ for $k<=16$, checks Theorem 3 by a complete search for $p<=31$ and the sets from its proof for $p<400$, and does the complete search for $N<=11$ in the proof of Theorem 4. The optional program #run("check/dimension.cpp") extends the table of dimensions to $n<=24$.

#sec[References]
#set text(size:9.3pt)
#set par(justify:false)
#enum(numbering:"[1]",spacing:0.62em,
[B. Bajnok, _Additive Combinatorics: A Menu of Research Problems_, CRC Press, 2018; #link("https://arxiv.org/abs/1705.07444")[arXiv:1705.07444].],
[S. Cambie, J. Gao, Y. Kim, H. Liu, The Erdős distinct subset sums problem in a modular setting, _Acta Arith._ 217 (2025), 295–307; #link("https://arxiv.org/abs/2308.03748")[arXiv:2308.03748].],
[J. A. Dias da Silva, Y. O. Hamidoune, Cyclic spaces for Grassmann derivatives and additive theory, _Bull. London Math. Soc._ 26 (1994), 140–146.],
[M. Kneser, Abschätzung der asymptotischen Dichte von Summenmengen, _Math. Z._ 58 (1953), 459–484.],
)
