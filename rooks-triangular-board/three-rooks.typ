#set document(title: "Three rooks on a triangle", author: "BIOS × Delirium Research Lab")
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
    Rooks on a triangular board #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10.5pt,lang:"en",fill:ink)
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

#let board(n, rooks, r: 10pt) = {
  let w = 2 * r * calc.cos(30deg)
  box(width: (n + 1) * w, height: n * 1.5 * r + 2 * r, {
    for z in range(n + 1) { for y in range(n + 1 - z) {
      let x = n - y - z
      let cx = (y + z / 2 + 0.5) * w
      let cy = (n - z) * 1.5 * r + r
      let here = (x, y, z) in rooks
      let corner(k) = (cx + r * calc.cos(30deg + k * 60deg), cy + r * calc.sin(30deg + k * 60deg))
      place(top + left, polygon(fill: if here { dark } else { rgb("#DDEDEA") }, stroke: 1pt + white, ..range(6).map(corner)))
    } }
  })
}
#label[COMBINATORICS   /   CHESSBOARD PROBLEMS]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[Three rooks on a triangle]
#v(4pt)
#text(size:13pt,fill:dark)[How many rooks guard a triangular board?]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

On a triangular board with hexagonal cells a rook moves along the rows in all three directions. How many rooks are needed to attack or occupy every cell? We show that for the board with $n+1$ cells on each side the smallest number is between $0.4387 n-0.43$ and $0.4584 n+2$. We also point out that a conjecture from 2022, which says that the smallest number is $floor(n\/2)+1$ [1], is false for every even $n>=6$ and every odd $n>=19$ by earlier results of Wagon and Pratt [2, 3]. On the board with side 7 three rooks are enough, while the conjecture says four.

#sec[1. The result]

The cells of the board are the triples $(x,y,z)$ of integers $x,y,z>=0$ with $x+y+z=n$. A rook attacks the cells that agree with its own cell in one of the three coordinates. Let $gamma(n)$ be the smallest number of rooks that attack or occupy all cells. This is the domination number of the simplicial rook graph $"SR"(3,n)$. Ahadi, Mollahajiaghaei and Dehghan conjectured that the cells $(i,i,n-2i)$ with $0<=i<=n\/2$ form a smallest set [1]. This would mean $gamma(n)=floor(n\/2)+1$.

#align(center, block(breakable:false, {board(6, ((0,2,4),(2,4,0),(4,0,2))); v(3pt); text(size:9.4pt,fill:grey)[The board with side 7, $n=6$. The rooks on $(0,2,4)$, $(2,4,0)$ and $(4,0,2)$ attack or occupy all 28 cells.]}))

It is easy to check the three rooks in the figure. The numbers 0, 2 and 4 occur in every coordinate. So a cell that is not attacked has all its coordinates in ${1,3,5,6}$. But three such numbers never add up to 6: if one of them is 6, the sum is too large, and otherwise it is odd.

The numbers $gamma(n)$ for $n<=23$ had been computed before, for the most part by integer programming. They are the sequence A229803 of the OEIS [2], which goes back to 2013 and counts the board by its side $n+1$:
$ 1,1,2,2,3,3,3,4,4,5,5,6,6,7,7,8,8,9,9,9,10,10,11,11 quad quad (n=0,1,...,23). $
So they already contradict the conjecture. Wagon [3] also described in 2013 how a set of rooks for $n$ gives one for $n+2$ with one more rook. Together with the sets for $n=6$ and $n=19$ (the latter is due to Pratt) this gives Theorem 3 below. Burger, Harborth and Nienborg [4] and Harborth and Nienborg [5] published papers on bounds for the same number. We had no access to them and do not know how their bounds compare with ours.

#theorem[Theorem 1.][For all $n>=0$ we have $quad 3/7 (n+1)<=gamma(n)<=11/24 n+2.$]

#theorem[Theorem 2.][For all $n>=0$ we have $quad gamma(n)>=c n-3/7$ with $c=(10+sqrt(10))\/30=0.43874...$]

This is better than the lower bound in Theorem 1 for $n>=85$. The upper bound has the constant $11\/24=0.45833...$

#theorem[Theorem 3 (Wagon, Pratt [3]).][We have $gamma(n)<=n\/2$ for all even $n>=6$ and $gamma(n)<=(n-1)\/2$ for all odd $n>=19$. Hence the conjecture is false for these $n$. By the computed values it is true for all other $n$.]

Rounded up, the lower bound in Theorem 1 is the exact value for all $n<=23$ except 13, 15, 17, 20 and 22. So 19 of these 24 values now have a proof without a computer. We do not know the limit of $gamma(n)\/n$. All computed values satisfy $gamma(n)>=11n\/24$.

#sec[2. The lower bound]

Let $D$ be a set of $k$ rooks that attack or occupy all cells. Let $X,Y,Z$ be the sets of the numbers that occur as first, second and third coordinates of rooks, and let $A,B,C$ be their complements in ${0,1,...,n}$. A cell $(x,y,z)$ is neither attacked nor occupied exactly if $x in A$, $y in B$ and $z in C$. So there are no $a in A$, $b in B$, $c in C$ with $a+b+c=n$.

If one of the sets $A,B,C$ is empty, then $k>=n+1$. Otherwise let $a_0,b_0,c_0$ be their smallest elements, and $N=n-a_0-b_0-c_0$.

Let $N<0$, so $a_0+b_0+c_0>=n+1$. We replace $a_0,b_0,c_0$ by integers that are not larger, not negative and have the sum $n+1$. All numbers less than $a_0$ are in $X$, all less than $b_0$ in $Y$ and all less than $c_0$ in $Z$. These are $n+1$ values, and every one of them is taken by some rook. No rook takes three of them, because its coordinates would have a sum of at most $n-2$. So $2k>=n+1$, which is more than we need.

Let $N>=0$. We call the first coordinate $x$ of a rook _small_ if $x<a_0$ and _middle_ if $a_0<=x<=a_0+N$. For the second and third coordinate we use $b_0$ and $c_0$ in the same way. There are $a_0+b_0+c_0=n-N$ small values, and each is taken by some rook. For $0<=u<=N$ the triple $(a_0+u,b_0,c_0+N-u)$ is a cell with $b_0 in.not Y$. So $a_0+u in X$ or $c_0+N-u in Z$. Hence $X$ and $Z$ together contain at least $N+1$ middle values. The same is true for $X$ and $Y$ and for $Y$ and $Z$. Adding the three inequalities we see that the rooks take at least $3/2 (N+1)$ middle values.

We give every small value the weight $3\/7$ and every middle value the weight $2\/7$. The values taken by a single rook have total weight at most 1. In fact, three small coordinates have a sum less than $n$, which is impossible. If two coordinates are small, for instance the first two, then the third is greater than $n-a_0-b_0=c_0+N$ and has no weight, and the total is at most $6\/7$. One small and two middle coordinates give $3\/7+4\/7=1$, and three middle coordinates give $6\/7$. Therefore
$ k>=3/7 (n-N)+2/7 dot 3/2 (N+1)=3/7 (n+1). $
This proves the lower bound in Theorem 1. #h(1fr) $square$

#sec[3. A better constant]

Now we prove Theorem 2. We use the notation of Section 2. If one of the sets $A,B,C$ is empty or $N<0$, we already know that $k>=(n+1)\/2$. If $N=0$, there are $n$ small values, each is taken by some rook, and no rook has three small coordinates, so $k>=n\/2$. Let $N>=1$ and
$ S_1={u in [0,N]: a_0+u in A}, quad S_2={u in [0,N]: b_0+u in B}, quad S_3={u in [0,N]: c_0+u in C}, $
where $[0,N]$ is the set of integers from 0 to $N$. Each of these sets contains 0, and by Section 2
$ u+v+w!=N quad "for all" u in S_1, v in S_2, w in S_3. quad quad (1) $
Let $s_i=|S_i|$, $s=s_1+s_2+s_3$, $F_i (t)=|S_i inter [0,t]|$, $M(t)=F_1(t)+F_2(t)+F_3(t)$, and let $sigma$ be the sum of all elements of $S_1$, of $S_2$ and of $S_3$. For $i!=j$ the sets $S_i$ and $N-S_j$ are disjoint, because the third set contains 0. So $e_(i j)=N+1-s_i-s_j>=0$. Put $delta=(e_12+e_13+e_23)\/2=3/2 (N+1)-s$.

#theorem[Lemma 4.][For $0<=t<=N$ we have $F_1(t)<=(t+e_23)\/2+1$. The same holds for $F_2$ with $e_13$ and for $F_3$ with $e_12$.]

#proof[Let $U=S_1 inter [0,t]$ and $V=S_2 inter [0,N-t]$. Both contain 0, so $|U+V|>=|U|+|V|-1$. By (1) the set $U+V subset [0,N]$ contains no element of $N-S_3$. Hence $F_1(t)+F_2(N-t)<=N+2-s_3$. The sets $S_2 inter [N-t+1,N]$ and $N-(S_1 inter [0,t-1])$ are disjoint subsets of $[N-t+1,N]$, so $s_2-F_2(N-t)+F_1(t-1)<=t$. We add the two inequalities and use $F_1(t-1)>=F_1(t)-1$. This gives $2F_1(t)<=t+2+e_23$.]

#theorem[Lemma 5.][For $0<=x<=N$ we have $M(x)+M(N-x)<=3/2 N+delta+9/2$.]

#proof[Let $t$ be the largest element of $S_3$ with $t<=N-x$. By (1) the sets $S_1 inter [0,N-t]$ and $(N-t)-(S_2 inter [0,N-t])$ are disjoint subsets of $[0,N-t]$. Since $x<=N-t$, we get $F_1(x)+F_2(x)<=N-t+1$. By Lemma 4, $F_3(N-x)=F_3(t)<=(t+e_12)\/2+1$. Together,
$ F_1(x)+F_2(x)+2F_3(N-x)<=N+3+e_12. $
We add this inequality and the two that we get by exchanging the roles of the three sets.]

#theorem[Lemma 6.][We have $sigma>=3/4 (N^2-1)-3/2 (N+1)delta$.]

#proof[The sum of the elements of $S_i$ is $sum_(t=0)^(N-1) (s_i-F_i (t))$, so $sigma=(N+1)s-sum_(t=0)^N M(t)$. By Lemma 5 the last sum is at most $(N+1)(3N+2delta+9)\/4$. Now we insert $s=3/2 (N+1)-delta$.]

#theorem[Lemma 7.][Let $0<=beta<=1\/(2N)$. Then
$ k>=sum_(i=1)^(a_0) psi(i)+sum_(i=1)^(b_0) psi(i)+sum_(i=1)^(c_0) psi(i)+(N+1)(1-beta/2 N)-s(1/3+beta/3 N)+beta sigma, $
where $psi(i)=min(1/2, 1/3+beta(N/3+i))$.]

#proof[We give the small value $a_0-i$ the weight $psi(i)$ and the middle value $a_0+u$ the weight $1/3+beta(N/3-u)>=0$, and we do the same for the second and the third coordinate. Large values have weight 0. We show that the three coordinates of a rook have total weight at most 1. They cannot all be small. If two are small, the third is large. If one is small, say $a_0-i$, and the others are $b_0+v$ and $c_0+w$ with $v,w<=N$, then $v+w=N+i$, and the total is at most $1+beta(N/3+i+2/3 N-v-w)=1$. If one is small, one is middle and one is large, it is at most $1/2+1/3+beta/3 N<=1$, and if one is small and two are large, it is at most $1/2$. If none is small, all three are middle, their sum gives $u+v+w=N$, and the total is $1$. All small values are taken by rooks, and so are the middle values $a_0+u$ with $u in.not S_1$ and the corresponding ones in the other coordinates. So $k$ is at least the total weight of these values, and this is the right-hand side.]

_Proof of Theorem 2._ Put $T=a_0+b_0+c_0=n-N$. Lemma 7 with $beta=0$ gives
$ k>=T/3+(N+1)/2+delta/3>=T/3+N/2. quad quad (2) $
Now take $beta=2\/(7N)$. Then $psi(i)=min(1/2, 3/7+(2i)/(7N))$. By Lemma 6 the terms of the bound in Lemma 7 that do not contain $psi$ are at least
$ 6/7 (N+1)-3/7 s+(2sigma)/(7N)>=3/7 N+3/14-3/(14N)-(3delta)/(7N)>=3/7 N-3/7, $
since $s>=3$ and therefore $delta<=3/2 (N-1)$. Let $G(a)=3/7 a+a^2/(7N)$ for $0<=a<=N\/4$ and $G(a)=G(N\/4)+(a-N\/4)\/2$ for larger $a$. This function is convex, and $sum_(i=1)^a psi(i)>=G(a)$ for all integers $a>=0$. So
$ k>=3/7 N-3/7+3G(T\/3). quad quad (3) $
We write $T=3alpha N$, so $n=(1+3alpha)N$. For $alpha<=1\/4$ the right-hand side of (3) is $N P(alpha)-3/7$ with $P(alpha)=3/7 (1+3alpha+alpha^2)$, and the right-hand side of (2) is $N(alpha+1/2)$. The two functions $P(alpha)$ and $alpha+1/2$ are equal for $alpha_0=(sqrt(10)-2)\/6$, where both are $c(1+3alpha_0)$. For $alpha<=alpha_0$ we use (2): the function $alpha+1/2-c(1+3alpha)$ is linear with the slope $1-3c<0$, and it is 0 at $alpha_0$. For $alpha>=alpha_0$ we use (3): $P(alpha)-c(1+3alpha)$ is convex and 0 at $alpha_0$, and its derivative $9/7+6/7 alpha_0-3c>0.13$ is positive there. For $alpha>=1\/4$ the right-hand side of (3) grows with the slope $3/2 N>3c N$. So in all cases $k>=c n-3/7$. #h(1fr) $square$

#sec[4. Sets of rooks]

(a) _From $n$ to $n+2$_ (Wagon [3]). We have $gamma(n+2)<=gamma(n)+1$. Move every rook of a set for $n$ from $(x,y,z)$ to $(x,y+1,z+1)$ and add a rook on $(n+2,0,0)$. The new rook attacks all cells with $y=0$ or $z=0$. Every other cell $(x,y,z)$ is attacked or occupied because $(x,y-1,z-1)$ was.

(b) _A system of triples._ Let $s=2r+1$ be odd. The $s$ triples
$ (t,t+r+1,2r+2-2t) quad (1<=t<=r), quad quad (t,t-r,4r+3-2t) quad (r+1<=t<=2r+1) $
have the sum $3r+3$, and each of the three coordinates runs through all numbers $1,2,...,s$.

(c) _The case $n=3s$ with odd $s$._ For every triple $(i,j,l)$ in (b) we put a rook on $(2i-1,2j-1,2l-1)$. This is a cell, since $2(3r+3)-3=3s$. These $s$ rooks take all odd numbers up to $2s-1$ in every coordinate. Let $p=ceil(s\/4)$. We add rooks that take the numbers $0,2,...,2p-2$ in every coordinate. These are $3p$ values. They can be put into pairs of values of different coordinates, with at most one value left over: list every number three times in a row, for the first, the second and the third coordinate, and take consecutive entries of the list as pairs. A rook can take both values of a pair because $2(2p-2)<=n$. So $ceil(3p\/2)$ rooks are enough. Suppose that a cell is not attacked. Each of its coordinates is an even number $>=2p$ or an odd number $>=2s+1$. Since $n$ is odd, one or three of them are odd. So their sum is at least $2s+1+4p>3s$, a contradiction. Hence
$ gamma(3s)<=s+ceil(3p\/2)<=s+3/2 dot (s+3)/4+1/2=11/24 n+13/8. $

(d) _The case $n=3s-3$ with odd $s$._ Now we put the rooks on $(2i-2,2j-2,2l-2)$. They take all even numbers up to $2s-2$ in every coordinate. With $p=ceil(s\/4)-1$ we add as before $ceil(3p\/2)$ rooks that take the numbers $1,3,...,2p-1$ in every coordinate. A cell that is not attacked has only odd coordinates $>=2p+1$ and even coordinates $>=2s$. Since $n$ is even, two or none of them are odd, and the sum is at least $2(2p+1)+2s>=3s-2>n$, a contradiction. Since $p<=(s-1)\/4$, this gives $gamma(3s-3)<=s+3/2 dot (s-1)/4+1/2=11/24 n+3/2$.

_Proof of Theorem 1._ The lower bound was shown in Section 2. Every $n$ that is divisible by 3 is covered by (c) or (d), and then $gamma(n)<=11/24 n+13/8$. For $n=3j+2$ we use (a) once and get $gamma(n)<=11/24 (n-2)+13/8+1<11/24 n+2$. For $n=3j+4$ we use (a) twice and get $gamma(n)<=11/24 (n-4)+13/8+2<11/24 n+2$. Finally $gamma(1)=1$. #h(1fr) $square$

_Proof of Theorem 3._ For even $n$ we start with the three rooks for $n=6$ and use (a). For $n=19$ the nine rooks on
$ &(0,8,11), (1,16,2), (2,12,5), (4,2,13), (6,6,7),\ &(8,10,1), (10,0,9), (12,4,3), (18,1,0) $
attack or occupy all cells, and we use (a) again. #h(1fr) $square$

#sec[5. Verification]

The program `check/rooks.py` builds the sets of Section 4 for all $n<=400$ and checks that every cell is attacked or occupied. It also checks the rooks for $n=6$ and $n=19$, compares both bounds with the computed values, and confirms these values for $n<=8$ by a complete search. The program `check/bound.py` tests the lemmas of Section 3 and the final inequality in exact arithmetic on many triples of sets with property (1). Theorem 2 was also proved in the proof assistant Lean 4 with Mathlib, from the definition of the board on (file `lean/RookBoard.lean`, theorem `Rooks.board_bound`). The proof was checked again by the independent kernel `nanoda`.

#sec[References]

#set text(size:9.8pt)
#set par(spacing:0.62em)

[1] A. Ahadi, M. Mollahajiaghaei, A. Dehghan, On the maximum number of non-attacking rooks on a high-dimensional simplicial chessboard, Graphs and Combinatorics 38 (2022), 52, #link("https://arxiv.org/abs/2102.00535")[arXiv:2102.00535].

[2] S. Wagon, Sequence A229803 in the On-Line Encyclopedia of Integer Sequences, #link("https://oeis.org/A229803")[oeis.org/A229803] (2013), with values by R. Pratt and W. H. Bird. See also J. DeMaio, H. L. Tran, Domination and independence on a triangular honeycomb chessboard, College Mathematics Journal 44 (2013), 307–314.

[3] S. Wagon, The hex queen, Macalester College Problem of the Week 1166, 2013, #link("https://stanwagon.com/potw/fall13/p1166.html")[stanwagon.com/potw/fall13/p1166.html], with an update by R. Pratt. See also S. Wagon, Graph theory problems from hexagonal and traditional chess, College Mathematics Journal 45 (2014), 278–287.

[4] A. Burger, H. Harborth, H. Nienborg, Bounds for rook domination on triangular hexagon boards, Geombinatorics 34 (1) (2024), 5–10.

[5] H. Harborth, H. Nienborg, Rook domination on hexagonal triangle boards, Geombinatorics 36 (2) (2026), from p. 72.

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. It has not been reviewed by an outside mathematician.]
