#set document(title: "Greedy and slow: a conjecture of Cowen on two-colourings of graphs", author: "BIOS × Delirium Research Lab")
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
    #text(weight:"bold",fill:dark)[BIOS × DELIRIUM] #h(5pt) / #h(5pt) Graph theory
    #h(1fr) Research note #h(5pt) · #h(5pt) 1 January 2027
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    The greedy algorithm for two-colourings of graphs #h(1fr) Working paper #h(7pt) / #h(7pt)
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



#label[GRAPH THEORY   /   LOCAL SEARCH]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[Greedy and slow]
#v(4pt)
#text(size:13pt,fill:dark)[A conjecture of Cowen on two-colourings of graphs]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

Colour the vertices of a graph with two colours. As long as some vertex has more neighbours of its own colour than of the other colour, recolour a vertex for which this excess is largest. Cowen conjectured that this greedy algorithm stops after a linear number of steps. We point out that the conjecture is false by a theorem of Papp and Wattenhofer from 2019, who studied the same process under another name. We also give a simple example: graphs with $n$ vertices and a colouring from which every run of the algorithm takes more than $n^(3\/2)\/39$ steps, with the exact number of steps, however ties are broken.

#sec[1. The result]

Let $G$ be a graph with $n$ vertices whose vertices are coloured with 0 and 1. The _gain_ of a vertex is the number of its neighbours with the same colour minus the number of its neighbours with the other colour. We say that a vertex _moves_ if it changes its colour. Then its gain changes its sign, and the number of edges between the two colours increases by the gain. The _greedy algorithm_ moves a vertex with the largest gain as long as the largest gain is positive. At the end every vertex has at least as many neighbours of the other colour as of its own. Such colourings were called integrated by Cowen [1, 2]. He conjectured that the greedy algorithm takes $O(n)$ steps for every initial colouring. This is Problem 19.5 of the 19th British Combinatorial Conference [1].

Every move increases the number of edges between the two colours, and this number is never larger than $n^2\/4$. So there are at most $n^2\/4$ steps. If one may move any vertex with positive gain, there are runs with about $2n^2\/25$ steps, as Kaul and West [3] showed.

Papp and Wattenhofer [4] study the same process under the name _minority process_. They show that even the best choice of the moves does not always help.

#theorem[Theorem 1 (Papp, Wattenhofer [4, Theorem 4]).][For every $epsilon>0$ there are a number $c>0$ and infinitely many $n$ with the following property. There is a graph with $n$ vertices and a colouring of its vertices with two colours such that every sequence of moves of vertices with positive gain that starts with this colouring and ends with a colouring without positive gains has at least $c n^(2-epsilon)$ moves.]

A run of the greedy algorithm is such a sequence. So Cowen's conjecture is false, and the exponent 2 in the trivial upper bound cannot be improved. Papp and Wattenhofer do not mention the conjecture, and we have not found this remark elsewhere. Their graphs are rather complicated. For the greedy algorithm there is a simple example with an exponent larger than 1.

#theorem[Theorem 2.][For every odd $k>=1$ there is a graph with $n=18k^2-4$ vertices and a colouring of its vertices for which every run of the greedy algorithm takes exactly $2k^3+4k^2-2$ steps. This is more than $n^(3\/2)\/39$.]

#theorem[Theorem 3.][There are graphs with $n$ vertices for infinitely many $n$ on which every run of the greedy algorithm that starts with all vertices in the same colour takes at least $c n^(2-epsilon)$ steps, where $epsilon>0$ is arbitrary and $c>0$ depends only on $epsilon$.]

To _join_ two sets of vertices means to add all edges between them.

#sec[2. A simple example]

Let $k$ be odd and $d=2k$. We take the following vertices.

- Sets $W_1,dots,W_k$ with $d$ vertices each, coloured 0. Let $W$ be their union.
- Sets $C_i^j$ with two vertices each, for $1<=i,j<=k$, coloured 1 if $i$ is odd and 0 if $i$ is even. Let $C_i$ be the union of $C_i^1,dots,C_i^k$.
- For $1<=i<k$ a vertex $u_i$ with the colour that $C_i$ does not have, and a set $V_i$ of $d+1$ vertices with the colour of $C_i$.

We join $C_i^j$ to $W_j$ for all $i$ and $j$, and $u_i$ to $C_i$ and to $V_i$, and $V_i$ to $C_(i+1)$. So in the sequence $C_1,u_1,V_1,C_2,u_2,V_2,dots,C_k$, which we call the _clock_, neighbouring sets are joined and have different colours. Together with $W$ these are $u=6k^2-2$ vertices. We add two sets $F_0$ and $F_1$ with $u+1$ vertices each, coloured 0 and 1, and join them to each other. Finally, every vertex of the clock gets a number of neighbours in $F_0$ if it is coloured 0, and in $F_1$ if it is coloured 1: 2 neighbours for $u_i$, $2k$ for the vertices of $V_i$, and for the vertices of $C_i$ we take 2 if $1<i<k$, 1 if $1<i=k$, $d+3$ if $1=i<k$, and $d+2$ if $i=k=1$.

The vertices of $F_0$ and $F_1$ never move, since they have $u+1$ neighbours of the other colour and at most $u$ other neighbours. So there are $n=3u+2$ vertices, of which at most $u$ move.

Consider a vertex $v$ of the clock that has not moved. Let $p$ be the number of its neighbours in the preceding set of the clock that have not moved, let $p'$ be the number of its neighbours in the following set that have moved, and if $v in C_i^j$, let $w$ be the number of vertices in $W_j$ with the same colour as $v$. Otherwise let $w=0$. We have chosen the number of neighbours in $F_0 union F_1$ such that the gain of $v$ is
$ 2-2p+2p'+2w quad "for" v in C_i, quad quad 1-2p+2p' quad "for" v=u_i "and for" v in V_i. quad quad (1) $
If $v$ has moved, its gain is the negative of this number, where $w$ now counts the vertices with the former colour of $v$. So if all neighbours of $v$ in the preceding set have moved, the gain of $v$ is negative.

The algorithm works in rounds. _At the beginning of round $i$_ the vertices of $W$ have moved $i-1$ times, the sets of the clock before $C_i$ have moved once, and $C_i$ and the sets after it have not moved. We show that then the following happens, and nothing else: every vertex of $C_i$ and every vertex of $W$ moves once, in some order, and if $i<k$, then $u_i$ moves, and then the vertices of $V_i$ move.

At the beginning of round $i$ the vertices of $W$ have the colour that $C_i$ does not have. The sets $C_(i-1),C_(i-2),dots,C_1$ have alternating colours, and if $i>1$, the first of them has the same colour as $C_i$, because it has moved. The same is true for $C_i,C_(i+1),dots,C_k$. As $k$ is odd, one of these two sequences has an odd and the other one an even number of members. So a vertex of $W_j$ has two more neighbours of the other colour than of its own colour, and its gain is $-2$. Each move in $C_i^j$ increases it by 2.

_The first part of the round._ The vertices of $C_i$ that have not moved have gain 2 by (1), as long as no vertex of the corresponding set $W_j$ has moved. The vertices of $W_j$ that have not moved have gain 2 if both vertices of $C_i^j$ have moved, and gain 0 or $-2$ otherwise. All other gains are at most 1. In fact, they are negative for the vertices that have moved in this round or in the clock. For $u_i$ the gain is at most 1. For the other $u_l$ and $V_l$ with $l>=i$ it is negative, because no vertex of the preceding set has moved. For $C_l$ with $l>i$ it is at most $2-2(d+1)+2d=0$. So the algorithm moves a vertex of $C_i$, or a vertex of $W_j$ for which both vertices of $C_i^j$ have moved, until all of them have moved.

_The second part._ Let $i<k$. Now $u_i$ has gain 1, and all other gains are at most 0. After $u_i$ has moved, the vertices of $V_i$ have gain 1. The vertices of $C_(i+1)$ have gain $2-2p<=0$ as long as some vertex of $V_i$ has not moved, because now $W$ has the colour that $C_(i+1)$ does not have. So all vertices of $V_i$ move, and we are at the beginning of round $i+1$. For $i=k$ no gain is positive any more, and the algorithm stops.

The number of steps is $k(2k+k d)+(k-1)(d+2)=2k^3+4k^2-2$. Since $(2k^3)^2 dot 39^2>(18k^2)^3$, Theorem 2 follows. #h(1fr) $square$

#sec[3. One colour at the start]

_Proof of Theorem 3._ Let $G$ be a graph with $n$ vertices and a colouring as in Theorem 1, and let $S$ be the set of its vertices with the colour 1. We add sets $P,Q,R$ with $20n$, $10n$ and $4n$ vertices and take disjoint subsets $P_1,P_2$ of $P$ with $3n$ and $4n$ vertices. We join $P$ to $Q$, $R$ to $P_1$, and $S$ to $R$ and to $P_2$. All vertices get the colour 0.

At first the gains are the degrees. They are $20n$ in $Q$, at most $15n$ in $P$, and smaller for all other vertices. So all vertices of $Q$ move. Afterwards the vertices of $P$ have $10n$ neighbours of the other colour in $Q$ and at most $5n$ other neighbours, so $P$ and $Q$ never move again. Now the vertices of $S$ have gain at least $8n-(n-1)$ until they move, the vertices of $R$ at most $4n$, and all others less than $n$. So all vertices of $S$ move, and they do not move back during this time. Then every vertex of $R$ has gain $3n-|S|>=2n$. As long as some vertex of $R$ has not moved, the gains in $S$ are at most $-4n+(4n-2)+(n-1)<2n$, and the other gains are less than $n$. So all vertices of $R$ move, and since $3n>|S|$, they never move again. From now on every vertex of $S$ has $4n$ neighbours of colour 1 in $R$ and $4n$ neighbours of colour 0 in $P_2$. They cancel, whatever colour it has. So the algorithm continues on $G$ as if the new vertices did not exist, and $G$ has the colouring from Theorem 1. The new graph has $35n$ vertices. #h(1fr) $square$

#sec[4. Verification]

The program `check/greedy.py` builds the graphs of Theorem 2 for $k<=5$ and the construction of Section 3 for the smallest of them, and runs the algorithm with several rules for ties. In all runs the number of steps is exactly the predicted one.

#sec[References]

#set text(size:9.8pt)
#set par(spacing:0.62em)

[1] P. J. Cameron (ed.), Research problems from the 19th British Combinatorial Conference, Discrete Mathematics 293 (2005), 313–320, #link("https://doi.org/10.1016/j.disc.2005.02.006")[doi:10.1016/j.disc.2005.02.006], Problem 19.5 (R. Cowen).

[2] R. Cowen, Integrated neighborhood colorings of graphs, 2021, #link("https://arxiv.org/abs/2112.07709")[arXiv:2112.07709].

[3] H. Kaul, D. B. West, Long local searches for maximal bipartite subgraphs, SIAM Journal on Discrete Mathematics 22 (2008), 1138–1144.

[4] P. A. Papp, R. Wattenhofer, Stabilization time in minority processes, 30th International Symposium on Algorithms and Computation (ISAAC 2019), LIPIcs 149, 43:1–43:19, #link("https://doi.org/10.4230/LIPIcs.ISAAC.2019.43")[doi:10.4230/LIPIcs.ISAAC.2019.43], #link("https://arxiv.org/abs/1907.02131")[arXiv:1907.02131].

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. It has not been reviewed by an outside mathematician.]
