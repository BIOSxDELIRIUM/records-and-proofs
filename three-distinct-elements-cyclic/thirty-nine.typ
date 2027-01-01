#set document(title: "Thirty-nine instead of forty: sums of three distinct elements in cyclic groups", author: "BIOS × Delirium Research Lab")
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
    Sums of three distinct elements in cyclic groups #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10.8pt,lang:"en",fill:ink)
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



#label[ADDITIVE COMBINATORICS   /   RESTRICTED SUMSETS]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[Thirty-nine instead of forty]
#v(4pt)
#text(size:13pt,fill:dark)[Sums of three distinct elements in cyclic groups]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

How few residues modulo $n$ can be sums of three distinct elements of a set with $m$ residues? In 2013 Bajnok gave an upper bound for this number for all $n$ and $m$ and found by computer that it is exact for $n<=40$. Later he conjectured that it is always exact. We show that this is not true. Sixteen residues modulo 410 have only 39 sums, and the conjecture says 40. For two infinite families of moduli we determine the exact minimum and all sets that attain it.

#sec[1. The results]

For a finite subset $A$ of an abelian group let $A^((3))$ be the set of all sums of three distinct elements of $A$, and let $rho(n,m)$ be the smallest size of $A^((3))$ for subsets $A$ of $ZZ_n$ with $m$ elements. Put $d_0=gcd(n,m-1)$ and
$ u(n,m)=min_(d|n) d(3 ceil(m\/d)-2), quad quad B(n,m)=min{u(n,m), 3m-e}, $
where $e=3+d_0$ if $d_0>=8$; $e=10$ if $d_0=7$, or if $d_0<=5$ and either 3 divides $n$ and $m$, or $3m-9$ divides $n$ and 5 divides $m-3$; $e=9$ if $d_0=6$, or if $m=6$ and 10 divides $n$ but 3 does not; and $e=8$ otherwise. Bajnok proved $rho(n,m)<=B(n,m)$ for $4<=m<=n$ [1, Corollary 16; 2, Corollary D.55] and conjectured that equality holds for all $n$ and $m$ [5, Conjecture 16; 2, Conjecture D.56].

#theorem[Theorem 1.][The conjecture is false. The 16 residues
$ 0, 41, 82, 123, 164, 205, 246, 287, 328, 369, quad 1, 83, 165, 247, 288, 370 $
modulo 410 have exactly 39 sums of three distinct elements, and $B(410,16)=40$.]

The first ten residues form the subgroup $H$ of order 10, and the others are $1+41c$ with $c in C={0,2,4,6,7,9}$. This is the set $C_2$ in [1, p. 4]. A sum of three distinct elements with at least one term in $H$ can be any element of $H$, $1+H$ or $2+H$. This gives 30 sums. The sums of three distinct elements of $C$ modulo 10 are all residues except 4. So there are 9 more sums, and $30+9=39$.

#theorem[Theorem 2.][(a) Let $q>=41$ be a prime. Then $rho(10q,16)=39$, and $B(10q,16)=40$.

(b) Let $q>=61$ be a prime. Then $rho(15q,23)=59$, and $B(15q,23)=60$.

The sets with the smallest number of sums are, in both cases, the images of $H union (1+q C)$ under the maps $x mapsto a x+b$ with $gcd(a,n)=1$. Here $H$ is the subgroup of order $d=10$ or $d=15$, and $C={0,2,4,6,7,9}$ or $C={0,1,3,4,6,9,10,13}$.]

The second set is the set $C_3$ in [1, p. 4].

The idea of adding a part of a coset to a full subgroup works in general.

#theorem[Proposition 3.][Let $d$ divide $n$, let $a>=1$ and $0<=k<=d$ with $3a<n\/d$, and let $C$ be a subset of $ZZ_d$ with $k$ elements. Then $rho(n,a d+k)<=3a d+|C^((3))|$.]

#proof[Let $H$ be the subgroup of order $d$ and $q=n\/d$. We take the cosets $H,1+H,dots,(a-1)+H$ and the $k$ elements $a+q c$ with $c in C$. A sum of three of these elements lies in $i+H$ with $0<=i<=3a$. For $i=3a$ all three terms come from the last part, and there are $|C^((3))|$ such sums. The other $3a$ cosets contain at most $3a d$ sums.]

A computation shows that 410 is the smallest $n$ for which this bound with a subgroup of order at most 14 is smaller than $B(n,m)$ for some $m$.

For sums of two distinct elements Bajnok had a similar conjecture [1, Conjecture 9]. Romman [3] refuted it in November 2026 with a set of the same kind, 19 residues modulo 444 with 34 sums. This example was the starting point for the present note. Bajnok also derived from the conjecture a formula for the smallest $m$ such that the sums of three distinct elements of every set of $m$ residues modulo $n$ are all residues [5, Theorem 18]. This formula is true. Mao [6] proved it in December 2026.

#sec[2. A lower bound by levels]

Let $q$ be a prime that does not divide $d$. We identify $ZZ_(d q)$ with $ZZ_d times FF_q$. For a set $A subset ZZ_d times FF_q$ with $m$ elements and $alpha in FF_q$ let $A_alpha={x:(x,alpha) in A}$. Let $alpha_0,dots,alpha_(r-1)$ be the indices with $A_alpha!=emptyset$, ordered such that the sizes $b_i=|A_(alpha_i)|$ do not increase, and $X_i={alpha_0,dots,alpha_i}$. For $sigma in FF_q$ let $R_sigma$ be the set of all $x$ with $(x,sigma) in A^((3))$. If $L_v$ is the number of $sigma$ with $|R_sigma|>=v$, then
$ |A^((3))|=L_1+L_2+dots+L_d. quad quad (1) $

Let $U(t)$ and $V(t)$ be the smallest numbers of sums of two and of three distinct elements of a subset of $ZZ_d$ with $t$ elements. We put $U(t)=0$ for $t<2$ and $V(t)=0$ for $t<3$. For positive integers let
$ W(t_1,dots,t_l)=min_(g|d) g(1+sum_i floor((t_i-1)\/g)), $
and $W=0$ if one of the numbers is 0. By Kneser's theorem a sum of sets in $ZZ_d$ with $t_1,dots,t_l$ elements has at least $W(t_1,dots,t_l)$ elements; here $g$ is the order of its stabilizer.

Let $0<=i<=j<=k<r$, and put $x=b_i$, $y=b_j$, $z=b_k$. For $(alpha,beta,gamma) in X_i times X_j times X_k$ we have $|A_alpha|>=x$, $|A_beta|>=y$ and $|A_gamma|>=z$. So $R_(alpha+beta+gamma)$ has at least the following number of elements:

#align(center)[#table(columns:(auto,auto,auto,auto,auto),inset:(x:9pt,y:4.5pt),
 head([all different],[$alpha=beta!=gamma$],[$beta=gamma!=alpha$],[$alpha=gamma!=beta$],[$alpha=beta=gamma$]),
 [$F=W(x,y,z)$],[$P=W(U(x),z)$],[$Q=W(U(y),x)$],[$R=W(U(x),y)$],[$V(x)$])]

#theorem[Lemma 4.][Let $s=i+j+k$. The sums $alpha+beta+gamma$ with $(alpha,beta,gamma) in X_i times X_j times X_k$ take at least $s+1$ different values if $s<q$. If $i<j$ and $s-1<q$, they take at least $s$ values under the condition $alpha!=beta$. The same holds for the other two pairs if their indices are different. If $i<j<k$ and $s-3<q$, they take at least $s-2$ values under the condition that $alpha,beta,gamma$ are different.]

#proof[This is the polynomial method of Alon, Nathanson and Ruzsa [4]. Let $f$ be $1$, or $X-Y$ (or the difference of the other pair), or $(X-Y)(X-Z)(Y-Z)$, and let $s'=s-deg f$. If there are at most $s'$ values, choose a set $D$ of $s'$ elements of $FF_q$ that contains them. The polynomial $f dot product_(c in D)(X+Y+Z-c)$ has degree $s$ and vanishes on $X_i times X_j times X_k$, so its coefficient at $X^i Y^j Z^k$ is zero by the Combinatorial Nullstellensatz. But this coefficient is $s'!\/(i!j!k!)$ times $1$, or the difference of the two indices, or $plus.minus (i-j)(i-k)(j-k)$, and it is not zero in $FF_q$.]

So for every triple $i<=j<=k$ we know lower bounds for the numbers $L_v$: $L_v>=s+1$ for $v<=min(F,P,Q,R,V(x))$; $L_v>=s$ for $v<=min(F,Q,R)$ if $i<j$, for $v<=min(F,P,R)$ if $j<k$, and for $v<=min(F,P,Q)$ if $i<k$; and $L_v>=s-2$ for $v<=F$ if $i<j<k$. In the last case $s-3<=3m-9$. In the other cases we need the bound only if the minimum is positive. Then $U(x)>0$, so $x>=2$. As the first $i+1$ sets have at least two elements, $m>=r+i+1$, and $s<=i+2(r-1)<=2m-4$. For $m=16$ and $m=23$ the numbers $3m-9$ and $2m-4$ are smaller than 41 and 61, so the conditions of Lemma 4 are satisfied for the primes in Theorem 2.

#sec[3. Proof of Theorem 2]

The values of $B$ follow from the definition. In (a) we have $d_0=5$ and $e=8$, so $3m-e=40$. The divisors 1, 2, 5, 10 of $n$ give 46, 44, 50, 40 in the formula for $u$, and the other divisors are at least 41. In (b) we have $d_0=1$ and $e=8$, so $3m-e=61$. The divisors 1, 3, 5, 15 give 67, 66, 65, 60, and the others are at least 61. Proposition 3 with $a=1$ gives the upper bounds $30+9$ and $45+14$.

For the lower bound we add the bounds for $L_1,dots,L_d$ from Section 2. The result depends only on $d$ and on the partition $b_0>=b_1>=dots$ of $m$ into parts of size at most $d$, and not on $q$. The program `check/triples.py` computes it for all partitions:

#align(center)[#table(columns:(auto,auto,auto,auto,auto),inset:(x:9pt,y:4.5pt),
 head([$d$],[$m$],[partitions],[smallest bound],[next bound]),
 [10],[16],[212],[39, only for $10+6$],[40],
 [15],[23],[1210],[59, only for $15+8$],[60])]

This proves the formulas for $rho$. It also shows that a set with the smallest number of sums consists of a full fibre and $m-d$ elements of another one. By an affine map of $FF_q$ the two indices become 0 and 1, and the set becomes $H union (1+q C)$ with a set $C subset ZZ_d$. Its sums fill three cosets and give $|C^((3))|$ elements in a fourth, so $|C^((3))|=d-1$. The program finds all such sets $C$ with $m-d$ elements. There are 20 for $d=10$ and 15 for $d=15$, and they are the images of the set in the theorem under the maps $x mapsto a x+b$ of $ZZ_d$ with $gcd(a,d)=1$. By the Chinese remainder theorem an affine map of $ZZ_d$ and an affine map of $FF_q$ together are an affine map of $ZZ_(d q)$. #h(1fr) $square$

#sec[4. Verification]

`check/triples.py` counts the sums in Theorem 1, computes the table in Section 3 and the extremal sets, checks the upper bounds for the primes $q<400$ in the two parts of Theorem 2, and searches for the smallest $n$ in the remark after Proposition 3. It needs about two seconds. The proof was found by a language model and checked, with an independent program for Section 2, by a model of another family.

#sec[References]

#set text(size:9.8pt)
#set par(spacing:0.62em)

[1] B. Bajnok, On the minimum size of restricted sumsets in cyclic groups, Acta Mathematica Hungarica 148 (2016), 228–256, #link("https://arxiv.org/abs/1305.2141")[arXiv:1305.2141].

[2] B. Bajnok, Additive Combinatorics: A Menu of Research Problems, CRC Press, 2018, #link("https://arxiv.org/abs/1705.07444")[arXiv:1705.07444v2].

[3] A. Romman, Disproof of Bajnok's Conjecture 9 on the minimum size of restricted double sumsets in cyclic groups, 2026, #link("https://github.com/aliromman/math/tree/main/conjectures/BajnokRestrictedMinimum")[github.com/aliromman/math].

[4] N. Alon, M. B. Nathanson, I. Ruzsa, The polynomial method and restricted sums of congruence classes, Journal of Number Theory 56 (1996), 404–417.

[5] B. Bajnok, The $h$-critical number of finite abelian groups, 2014, #link("https://arxiv.org/abs/1412.4058")[arXiv:1412.4058].

[6] Y. Mao, The restricted three-critical number of a cyclic group, 2026, #link("https://doi.org/10.5281/zenodo.25739055")[doi:10.5281/zenodo.25739055].

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. It has not been reviewed by an outside mathematician.]
