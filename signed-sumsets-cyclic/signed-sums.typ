#set document(title: "Eight instead of nine: signed sums in cyclic groups", author: "BIOS × Delirium Research Lab")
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
    #text(weight:"bold",fill:dark)[BIOS × DELIRIUM] #h(5pt) / #h(5pt) Combinatorics
    #h(1fr) Research note #h(5pt) · #h(5pt) 1 January 2027
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    Signed sums in cyclic groups #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10.4pt,lang:"en",fill:ink)
#set par(justify:true,leading:0.68em,spacing:0.9em)
#set math.equation(numbering:none)
#show math.equation.where(block:true):set block(above:0.75em,below:0.75em)
#show link: set text(fill:accent)
#let sec(t) = block(above:1.45em,below:0.6em)[#text(font:sans,weight:"bold",size:12.5pt,fill:dark,t)]
#let theorem(a,b) = block(width:100%,fill:light,inset:(x:11pt,y:9pt),stroke:(left:2pt+accent),above:10pt,below:11pt)[#text(fill:accent,weight:"bold")[#a] #b]
#let proof(body) = [#text(style:"italic")[Proof.] #body #h(1fr) $square$]
#let run(body)=text(font:"Menlo",size:8.5pt,fill:dark,body)
#let head(..args) = table.header(..args.pos().map(t=>table.cell(fill:dark)[#text(font:sans,weight:"bold",size:9pt,fill:white,t)]))
#set table(stroke:(x:none,y:0.48pt+linec),align:left+horizon,inset:(x:6pt,y:5.2pt))
#show table: set par(justify:false)
#show table: set text(size:10.4pt)

#let Zn = $bb(Z)_n$
#label[COMBINATORICS   /   SUMSETS]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[Eight instead of nine]
#v(4pt)
#text(size:13pt,fill:dark)[Signed sums in cyclic groups and a conjecture of Matzke]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

Choose $m$ residues modulo $n$ and form all sums of at most $s$ of them, where every term may be repeated and may have a plus or a minus sign. What is the smallest possible number of different sums? Matzke proposed a formula in 2013, and Bajnok's book of research problems [1] asks for a proof or a disproof. The formula is false. Modulo 22 the four residues 0, 1, 11, 21 have only eight sums of at most two terms, while the formula predicts nine. We determine the smallest number for all cyclic groups. The formula fails in infinitely many cases, and whenever it fails it is too large by exactly one.

#sec[1. The result]

Let $n,m,s$ be positive integers with $m<=n$. For a set $A$ of $m$ residues modulo $n$ let $[0,s]_(plus.minus)A$ be the set of all sums $sum_(a in A)lambda_a a$ with integers $lambda_a$ and $sum_a |lambda_a|<=s$. The empty sum 0 is included. Let $rho(n,m,s)$ be the smallest size of this set over all $A$ with $m$ elements. In [1] it is written as $rho_(plus.minus)(Zn,m,[0,s])$. For a divisor $d$ of $n$ put
$ k_d=ceil(m\/d), quad quad f_d=d(1+s(k_d-1)), $
and let $v(x)$ be the largest power of 2 that divides $x$. Theorem D.37 of [1], due to Matzke, says that $rho(n,m,s)<=M(n,m,s)$, where $M(n,m,s)$ is the smallest of the numbers
$ f_d quad "if" v(d k_d)<=v(n), quad quad f_d+s d quad "if" v(d k_d)>v(n), $
taken over all divisors $d$ of $n$. Conjecture D.38 says that equality holds. Problem D.39 asks for a proof or a disproof.

#theorem[Theorem 1.][Let $O$ be the smallest of the numbers $f_d$ over all divisors $d$ of $n$ for which $k_d$ is odd. Then
$ rho(n,m,s)=cases(min{O,s m} & "if" n "is even",min{O,s m+1} quad & "if" n "is odd",) quad quad M(n,m,s)=min{O,s m+1}. $]

So the conjecture is true for odd $n$. For even $n$ it is false exactly if $O>s m$, and then the true value is smaller by one. The smallest counterexample with $s>=2$ is $n=22$, $m=4$, $s=2$ with
$ A={0,1,11,21}, quad quad [0,2]_(plus.minus)A={0,1,2,10,11,12,20,21}. $
The divisors 1, 2, 11, 22 of 22 give the numbers 9, 10, 11, 22 in the formula for $M$. There are infinitely many cases: for every $s$ and every prime $p>4s$ the set ${0,1,p,2p-1}$ has $4s$ sums modulo $2p$, and the conjecture predicts $4s+1$. For $s=1$ the formula for $M$ also differs from Proposition D.36 of [1], for instance for $n=6$ and $m=4$, so the conjecture was probably meant for $s>=2$.

#sec[2. Proof]

_Symmetric sets._ For a set $A$ of residues put $B={0} union A union (-A)$. Then $[0,s]_(plus.minus)A=s B$, the set of all sums of exactly $s$ elements of $B$: a shorter sum can be filled up with zeros. Conversely, if $B$ is any set with $0 in B$, $B=-B$ and at least $m$ elements, then $[0,s]_(plus.minus)A subset.eq s B$ for every $A subset.eq B$ with $m$ elements. Hence $rho(n,m,s)$ is the smallest size of $s B$ over all sets $B$ of this kind. A similar reduction is Theorem 3.4 of [3].

_Lower bound._ Let $B$ be such a set. Let $H$ be the group of all $h$ with $h+s B=s B$, let $d$ be its order, $N=n\/d$, and let $X$ be the image of $B$ in the quotient by $H$, which we identify with $bb(Z)_N$. Then $|s B|=d|s X|$ and $|X|>=k_d$. No element $g eq.not 0$ satisfies $g+s X=s X$, and so none satisfies $g+j X=j X$ for some $j<=s$. By Kneser's theorem [2]
$ |j X|>=|(j-1)X|+|X|-1 quad quad (2<=j<=s). quad quad (1) $

(a) Let $k_d$ be odd. Adding the inequalities (1) we get $|s B|>=d(1+s(|X|-1))>=f_d>=O$.

(b) Let $k_d$ be even and $|X|>k_d$. In the same way $|s B|>=d(1+s k_d)>=s m+1$.

(c) Let $k_d$ be even and $|X|=k_d$. The set $X$ is symmetric and contains 0. Its elements different from 0 and $N\/2$ come in pairs $x,-x$. So $X$ can have an even number of elements only if $N$ is even and $N\/2 in X$. In particular $n$ is even. All sets $j X$ are symmetric and contain 0 and $N\/2$, so their sizes are even as well. The right-hand side of (1) is odd, and therefore $|j X|>=|(j-1)X|+|X|$. This gives $|s B|>=d s k_d>=s m$.

Hence $rho(n,m,s)>=min{O,s m}$ for even $n$. For odd $n$ case (c) is impossible and $rho(n,m,s)>=min{O,s m+1}$.

_Upper bound._ Let $k_d$ be odd and $N=n\/d$. Then $k_d<=N$. Let $B$ consist of all residues that are congruent modulo $N$ to a number between $-(k_d-1)\/2$ and $(k_d-1)\/2$. Then $|B|=d k_d>=m$ and $|s B|<=d(1+s(k_d-1))=f_d$. So $rho(n,m,s)<=O$.

If $m$ is odd, then $O<=f_1=1+s(m-1)<=s m$, and we are done. Let $m$ be even. If $n$ is odd, the residues of the numbers from $-m\/2$ to $m\/2$ form a set $B$ with $m+1<=n$ elements and $|s B|<=s m+1$. Now let $n$ be even. We may assume that $s m<n$. If $m$ is not divisible by 4, then $k_2=m\/2$ is odd and $O<=f_2=s m-2(s-1)<=s m$. Finally let $m=4a$ and $g=n\/2$. Then $2a<g$. The set
$ B={x+epsilon g: |x|<=a-1, epsilon in {0,1}} union {a,-a} $
is symmetric, contains 0 and has $2(2a-1)+2=m$ elements. A sum of $s$ elements of $B$ has the form $x+epsilon g$ with $|x|<=s a$. If $|x|=s a$, then all terms are equal to $a$ or all are equal to $-a$, and the sum is $plus.minus s a$. So $|s B|<=2(2s a-1)+2=s m$. This proves the formula for $rho$.

_The formula for $M$._ If $v(d k_d)>v(n)$, the number in the formula is $d(1+s k_d)>=s m+1$. This cannot happen for odd $k_d$, where the number is $f_d>=O$. Let $k_d$ be even and $v(d k_d)<=v(n)$, and put $r=v(k_d)$. Then $r d$ divides $n$, the number $k_(r d)=k_d\/r$ is odd and $f_d=f_(r d)+(s-1)(r-1)d>=O$. So $M>=min{O,s m+1}$. On the other hand $M<=O$, and the divisor $d=1$ gives a number that is at most $1+s(m-1)+s=s m+1$. #h(1fr) $square$

_The smallest case._ Suppose that $s>=2$, $n$ is even and $O>s m$. Then $m$ is divisible by 4, as we have seen. Since $O<=f_n=n$, we have $m<=n\/2$, so $k_(n\/2)=1$ and $n\/2>=O>s m>=8$. So $n>=18$, and for $n=18$ and $n=20$ only $m=4$ and $s=2$ are left. But $f_6=6$ for $n=18$ and $f_4=4$ for $n=20$. Hence $n>=22$.

_The best sets._ Let $n$ be even and $O>s m$. Every set $A$ of $m$ residues with exactly $s m$ sums is symmetric, contains 0 and $n\/2$, and has exactly $j m$ sums of at most $j$ terms for $1<=j<=s$. In fact only case (c) is possible for $B={0} union A union (-A)$, with equality everywhere. So $d k_d=m$, and $B+H$ has $d|X|=m$ elements. It follows that $A=B=B+H$. Then $A$ contains all residues whose image in $bb(Z)_N$ is 0 or $N\/2$, and $n\/2$ is one of them. The set $j B$ is a union of cosets of $H$, and so it has $d|j X|=d j k_d=j m$ elements.

#sec[3. Verification]

The program `check/signed_sums.py` computes $rho(n,m,s)$ without the theorem. It goes through all sets $A$ for $n<=16$ and $s<=4$, through all symmetric sets $B$ for $n<=30$ and $s<=6$, and through all 7315 sets of four residues modulo 22. All values agree with Theorem 1. It also compares both formulas for $M$ for $n<=200$ and $s<=8$. The proof was found by a language model and checked step by step by a model of another family.

#sec[References]

#set text(size:9.8pt)
#set par(spacing:0.62em)

[1] B. Bajnok, Additive combinatorics: a menu of research problems, CRC Press, 2018, #link("https://arxiv.org/abs/1705.07444")[arXiv:1705.07444], Section D.2.2. The conjecture is attributed there to R. Matzke, It's the least we can do, 2013.

[2] M. Kneser, Abschätzung der asymptotischen Dichte von Summenmengen, Mathematische Zeitschrift 58 (1953), 459–484.

[3] R. K. Mistri, N. Prajapati, Signed sumsets and restricted signed sumsets in groups and fields, #link("https://arxiv.org/abs/2605.03483")[arXiv:2605.03483] (2026).

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. It has not been reviewed by an outside mathematician.]
