#set document(title: "Eleven Ramsey tests for the missing Moore graph", author: "BIOS × Delirium Research Lab")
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
#set page(paper:"a4", margin:(top:25mm,bottom:24mm,left:24mm,right:24mm),
  header:context [#set text(font:sans,size:8.5pt,fill:grey)
    #text(weight:"bold",fill:dark)[BIOS × DELIRIUM] #h(5pt) / #h(5pt) Combinatorics
    #h(1fr) Research note #h(5pt) · #h(5pt) 30 December 2026
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    Eleven Ramsey tests #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:12.4pt,lang:"en",fill:ink)
#set par(justify:true,leading:0.73em,spacing:0.94em)
#set math.equation(numbering:none)
#show math.equation.where(block:true):set block(above:0.75em,below:0.75em)
#show link: set text(fill:accent)
#let title(k,t) = [#label(k) #v(3pt) #text(size:21.6pt,weight:"semibold",fill:dark,t) #v(5pt)]
#let sub(t) = block(above:1.12em,below:0.45em)[#text(font:sans,weight:"bold",size:11pt,fill:dark,t)]
#let theorem(a,b) = block(width:100%,fill:light,inset:(x:11pt,y:9pt),stroke:(left:2pt+accent),above:9pt,below:10pt)[#text(fill:accent,weight:"bold")[#a] #b]
#let run(body)=text(font:"Menlo",size:8.5pt,fill:dark,body)
#let refnote(body)=block(width:100%,above:11pt,inset:(y:4pt))[
  #set text(font:sans,size:8.9pt,fill:grey)
  #set par(justify:false,leading:0.55em)
  #body]
#let head(..args) = table.header(..args.pos().map(t=>table.cell(fill:dark)[#text(font:sans,weight:"bold",size:9pt,fill:white,t)]))
#set table(stroke:(x:none,y:0.48pt+linec),align:(x,y)=>if x==0 {left+horizon} else {center+horizon},inset:(x:6pt,y:5.6pt))
#let r(m,n) = $R_#m (#n)$
#let name(s)=text(weight:"bold",fill:dark,s)

#label[GRAPH THEORY   /   RAMSEY NUMBERS]
#v(6pt)
#text(size:29pt,fill:dark,weight:"semibold")[Eleven Ramsey tests for the\
missing Moore graph]
#v(8pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(9pt)

Write $R_m (n) = R(C_4,K_(m,n))$ for the ordinary two-colour Ramsey number. We give eleven parameter pairs for which reaching 3,251 is equivalent to the existence of a Moore graph of degree 57 and diameter two. In all eleven cases we also classify the avoiding graphs on 3,250 specified vertices. The existence question remains open.

#theorem[Theorem 1.][For every entry in the table, $R_m (n)=3251$ if and only if a Moore graph of degree 57 exists. Otherwise $R_m (n)$ lies in the closed interval in the same row. The bounds in the third column hold unconditionally.]

#table(columns:(1fr,1.24fr,2fr,1.8fr),inset:(x:6pt,y:5pt),
  head([Small part $m$],[Large part $n$],[Lower bound],[Upper if absent]),
  [3],[3081, 3082],[3243, 3244],[3249, 3250],
  [5],[2973, 2974],[3233, 3234],[3249, 3250],
  [7],[2869, 2870],[3226, 3227],[3249, 3250],
  [9],[2769, 2770],[3219, 3220],[3249, 3250],
  [11],[2673, 2674],[3212, 3213],[3249, 3250],
  [13],[2581],[3205],[3250])

Values within a row correspond in order. For example, $R_9 (2769)$ cannot be 3250. For this parameter a lower bound of 3250 would already settle the existence question affirmatively. An upper bound of 3250 for any of the eleven entries would settle it negatively.

#sub[What changes when two vertices are added]
The critical number of uncovered vertices decreases by $114-2s$ on passing from $s$ to $s+2$. We exploit this by counting, for each vertex, just its neighbours in the uncovered set. The argument for eleven vertices requires a second count on a low-degree subset. At thirteen we pay one extra vertex in the descent, so the last row has a different conclusion.

#refnote[The criterion at 3081 is present in the laboratory’s earlier version 7. A companion Lean 4 package gives complete formal proofs, including the earlier triple results. This AI-assisted working paper has no external referee report. The literature search does not establish priority.]

#pagebreak()
#title[01   /   SETUP][Covers and the triple criterion]

A Moore graph of degree 57 in this note is a 57-regular graph on $57^2+1=3250$ vertices with no triangles or four-cycles. A radius-two count shows that every nonadjacent pair has a unique common neighbour. All graphs are simple. Copies in the Ramsey problem are subgraphs and need not be induced.

Let $G$ have $M$ vertices. Put $P(x) = {x} union N(x)$ and $W(S) = union_(x in S) P(x)$. Call $G$ #emph[good] for $(m,n)$ if it has no four-cycle and its complement has no $K_(m,n)$. The second condition is
$ abs(W(S)) >= M-n+1 quad "for every" quad abs(S)=m. $

#sub[The inherited starting point]
We use the following triple statements, with their Lean proofs included in the companion package.

+ No good graph of order 3251 exists for either $(3,3081)$ or $(3,3082)$.
+ A good graph of order 3249 for $(3,3081)$ implies Moore existence.
+ On 3250 specified vertices, the good graphs for $(3,3081)$ are precisely the Moore graphs. Those for $(3,3082)$ are precisely Moore graphs with at most one edge erased.

The parameter 3081 is the earlier reduction in [1]. The second triple criterion and its classification enter through #run[RamseySecondGraph.lean]. In particular, a claimed proof of nonexistence cannot be used to dispense with either alternative [2].

#sub[The easy direction for all part sizes]
For an $m$-set $S$ in a $k$-regular graph of girth at least five, let $a_z=abs(N(z) inter S)$. Counting ordered pairs in $S$ with a common neighbour and excluding adjacent pairs gives
$ sum_z a_z = m k, quad sum_z a_z^2 + sum_(z in S) a_z + m <= m(m+k). $
On $S$ use $3a_z+1 <= a_z^2 + a_z+2$. Off $S$ use $3a_z <= a_z^2 + 2 bold(1)_(a_z>0)$. Summing yields
$ 2 abs(W(S)) >= 2m(k+1)-m^2. $
Consequently a Moore graph is good for $(m,n_m)$ where
$ n_m = 3251-58m+floor(m^2/2). $
Removing one edge loses at most one point of any closed cover. The resulting graph is good for $(m,n_m+1)$ as well.

#refnote[Formal sources · #run[MooreBand.cover] gives the cover bound. The triple inputs are in #run[RamseyC4K3_MooreMain], #run[RamseyEndpoint], #run[RamseyExcessBounds] and #run[RamseySecondGraph].]

#pagebreak()
#title[02   /   THE COUNT][What the uncovered set forces]

Assume $3249 <= M <= 3251$ and $G$ is good for $(s+2,n)$. Fix $abs(S)=s$. Write
$ U=V(G) without W(S), quad L=abs(U), quad T=W(S) without S, quad t=abs(T). $
For any vertex $x$ put $a_x=abs(N(x) inter U)$ and $b_x=abs(N(x) inter T)$. When $x in U$, its degree is $D_x=a_x+b_x$. Moreover $b_x <= s$ because each member of $S$ can share at most one neighbour with $x$.

#theorem[Pair constraint.][For distinct $x,y$ outside $S$ the union of $P(x) inter U$ and $P(y) inter U$ has size at least $L+1-n$.]

Indeed the two vertices augment $S$ to a set of the required size. The two individual sizes are $a_x + bold(1)_(x in U)$ and $a_y + bold(1)_(y in U)$. Counting ordered pairs of distinct members of $U$ gives
$ sum_(v in V(G)) a_v (a_v-1) <= L(L-1). $ 
Also $sum_(x in U) b_x = sum_(y in T) a_y$. These two counts link the internal and boundary degrees without assuming the ambient graph is regular.

#sub[Disjoint branches]
Fix $x in U$. For each $y in N(x)$ the set $N(y) without (W(S) union P(x))$ has at least $L+1-n-(a_x+1)$ elements by the pair constraint. These sets are disjoint since a repeated vertex closes a four-cycle through $x$. They fit in $U without P(x)$. Hence
$ D_x (L+1)+a_x+1 <= D_x (n+a_x+1)+L. $ 
This inequality is valid even when the individual lower bound is negative.

#sub[A short interval]
We have $L<= n+115$. Otherwise two vertices of $U$ with at most 57 neighbours each in $U$ would cover at most 116 points of $U$, whereas at least 117 are required. Thus at least $L-1$ vertices have $a_x>=58$, and the ordered pair bound gives $L>=58 dot 57=3306$, a contradiction.

Set $d=57-s$ and suppose $L>=n+2d$. All but at most one member of $U$ have $a_x>=d$. All but at most one of $T$ have $a_y>=d+1$. A vertex in $U$ with $b_x=s$ will be called full. The exceptional vertex in each estimate will be charged separately.

#refnote[Formal sources · #run[OddCount.lean], #run[OddStar.lean] and #run[OddBudget.lean]. The pair constraint allows extra graph edges and hence applies to ordinary Ramsey numbers.]
#pagebreak()
#title[03   /   THE FIRST THREE TRANSFERS][From triples to nine vertices]

#theorem[Descent lemma.][Let $s in {3,5,7}$, $n in {n_(s+2), n_(s+2)+1}$ and $3249<=M<=3251$. If $G$ is good for $(s+2,n)$ then it is good for $(s,n+2d)$, with $d=57-s$.]

Otherwise some $S$ leaves $L>=n+2d$ uncovered vertices. Let $F$ count the full vertices of $U$ having $a_x>=d$. Summing $b_x$ and using the two exceptions on the previous page yields
$ F >= (d+1)(t-1)-(s-1)L-1. $
At a vertex counted by $F$ write $a_x=d+z$, so $D_x=57+z$. The disjoint-branch inequality becomes weaker on replacing $L$ by $n+2d$, because its left side minus its right side is increasing in $L$. After cancellation it gives
$ z^2+(s-1)z >= 56d+1-n. $
Thus $z>=e$ for the value $e$ shown below. Write $f(j)=j(j-1)$. Writing the lower estimate for the ordered pair count minus its upper estimate gives
$ Delta=(t-1) f(d+1)+(L-1) f(d)+ F (f(d+e)-f(d))- f(L). $
It must be nonpositive. Use $L_"max"=n_"max"+115$, $t_"min"=3249-s-L_"max"$, and the lower bound on $F$ with these two choices. The term $(L-1)(d(d-1)-L)$ decreases throughout the relevant interval.

#table(columns:(1fr,1fr,1fr,1.6fr,1.4fr,1.1fr,1.1fr,1.9fr),
 head([$s$],[$d$],[$e$],[Max. $n$],[Max. $L$],[Min. $t$],[Min. $F$],[Min. $Delta$]),
 [3],[54],[7],[2974],[3089],[157],[2401],[1,678,342],
 [5],[52],[5],[2870],[2985],[259],[1733],[653,196],
 [7],[50],[4],[2770],[2885],[357],[845],[1,400])
Each row gives a contradiction. The companion files also give a separate proof for $s=3$ based on the degrees in a five-set.

#sub[The next step away from the boundary]
For $s=9$ take $n=2673$ or 2674. Suppose $L>=n+97$. If $L<=n+99$, the sharper substitution $L=n+97$ gives $z^2+7z>=71$ at a full vertex with $a_x=48+z>=48$. Thus $e=6$. The same calculation with $L<=2773$, $t>=467$, and $F>=649$ gives $Delta>=56202$.

If $L>=n+100$, all but one vertex on each side have degrees into $U$ of at least 50 and 51, respectively. Now $L<=2789$ and $t>=3249-9-2789=451$. The excess is at least $450 dot 2550-2788(2789-2450)=202368$. Only $L=n+96$ remains.

#pagebreak()
#title[04   /   THE NARROW CASE][The low-degree set at eleven]

Keep $s=9$ and $n in {2673,2674}$, and assume $n+576<=M<=3251$. In the remaining case $L=n+96$ we have $2769<=L<=2770$ and $471<=t<=473$. We will prove that this case too is impossible.

Let $R={x in U : a_x<=48}$, $r=abs(R)$ and $D=U without R$. Let $F$ now count the full vertices in $D$. The pair constraint requires a union of at least 97 points in $U$. Two adjacent members of $R$ would cover at most 96 since each belongs to both closed neighbourhoods. Thus $R$ is independent.

For integers $v>=0$ and $k>=0$ we use the tangent inequality
$ f(v)>=2 k v-k(k+1). $
If every pair of entries in a list of length at least two sums to at least $2k-1$, its total is at least $k$ times its length minus one. Indeed, at most one entry is below $k$ and a second entry absorbs all but one unit of the shortfall.

#sub[First use of the ordered pair count]
The entries $a_y$ on $T$ sum to at least $49t-1$. Taking the tangent at 48 gives a contribution of at least $2352t-96$. The full vertices in $D$ have $a_x>=50$ by the disjoint-branch inequality. Hence $D$ contributes at least $2352(L-r)+98F$. The boundary sum is at most $8L+r+F$, so $F>=49t-1-8L-r$. For $r<=1$, summing these two contributions alone exceeds $L(L-1)$ by at least 40,120. Hence $r>=2$.

Pairing each vertex with a second member of $R$ shows that every member has at least 47 neighbours in $U$. No such vertex is full. Substituting $a_x=47$ or 48 and $D_x=a_x+9$ violates the disjoint-branch inequality. Put $F_0=49t-1-8L$. Now $F>=F_0$, and the $a_x$ on $R$ sum to at least $48r-1$. The tangent at 47 gives a contribution of at least $2256r-94$. We obtain
$ 98(F-F_0) <= L(L-1)-2352(L+t)+190-98F_0+96r
  <= 96r-42476. $
The constant is obtained at $L=2770$ and $t=471$. Consequently $r>=443$, and $F-F_0<= r-433$. At least $8r-(F-F_0)>=7r+433$ edges join $R$ to $T$.

#sub[Second use of the ordered pair count]
Count common neighbours of pairs in $R$. The degrees into $R$ sum to at least $48r-1$ on $D$ and at least $7r+433$ on $T$. Applying the tangents with slopes $2i$ and $2j$ gives the contradiction detailed on the next page.

#pagebreak()
#title[05   /   THE LAST TRANSFER][From eleven to thirteen]

For the preceding count, all integers $i,j>=0$ must satisfy
$ 2i(48r-1)+2j(7r+433) <= r(r-1) + i(i+1)(L-r) + j(j+1)t. $
Replace $L$ and $t$ on the right by 2770 and 473. The left side minus the enlarged right side is concave in $r$. Even at its smaller endpoint value it is positive on each of the following intervals.

#table(columns:(2fr,1fr,1fr,2.2fr),head([Interval for $r$],[$i$],[$j$],[Minimum excess]),
 [443 to 600],[9],[7],[486],
 [600 to 1200],[15],[12],[21,174],
 [1200 to 2770],[40],[25],[728,520])
Thus a good graph for $(11,n)$ must also be good for $(9,n+96)$ in the stated range. The restriction on $M$ keeps $t$ between 471 and 473 in this narrow case.

#theorem[Final descent.][If $3250<=M<=3251$, goodness for $(13,2581)$ implies goodness for $(11,2674)$.]

Assume instead that some eleven-set $S$ has $L>=2674$ and put $n=2581$. By the short interval $L<=2696$. Two vertices outside $S$ cover at least 94 points in $U$. For $x in U$, all neighbours of $x$ are outside $S$. Any two of these neighbours have $a$-values summing to at least 92. Thus for $D_x>=2$ their sum is at least $46D_x-1$. It is at most $L+D_x$ because every point of $U$ other than $x$ has at most one common neighbour with $x$. Consequently $D_x<=59$.

A full vertex with $a_x>=46$ would have $46<=a_x<=48$. The inequality
$ (a_x+11)(L-n-a_x)+a_x+1 <= L $
fails throughout this interval, already at $L=n+93$. With at most one smaller $a_x$ in $U$ this gives $sum_(y in T) a_y <= 10L+1$.

On $T$, at most one degree into $U$ is below 47. There are at most 57 such degrees at or below 47. In fact, if two or more are at most 47, their sets of neighbours in $U$ must all have size 47 and be disjoint. For $L<=n+95$ the sum is at least $48t-104$. For $n+96<=L<=n+98$ all but one are at least 49. For $L>=n+99$ all but one are at least 50. For the three ranges, substituting $t=M-L-11$ gives lower bounds of 26,920, 27,391 and 27,100 respectively. Each exceeds $10L+1$ in its own range.

#refnote[The transfer costs 93 here, one more than the direct difference of 92. It leads to the second eleven-vertex threshold. An adjacent criterion at 2582 does not follow.]

#pagebreak()
#title[06   /   THE CONCLUSION][Why the tests are equivalent]

For $m$ equal to 3, 5, 7, 9 or 11 take $n=n_m+b$, where $b$ is zero or one. Successive transfers send any good graph to a good graph on the same vertices for $(3,3081+b)$. The order range needed in the last transfer is $3249+b<=M<=3251$, so every step is valid at both 3251 and $3249+b$.

The triple statements on page 2 exclude order 3251 in both cases. They also exclude order $3249+b$ if a Moore graph does not exist. At $m=13$ and $n=2581$ we reach the second triple parameter, so the smaller excluded order in the absence case is 3250. Conversely, a Moore graph on 3250 vertices meets all eleven avoidance conditions by the closed-cover bound. This proves the equivalences and the upper sides of the table.

#theorem[Theorem 2.][For $m in {3,5,7,9,11}$, take a graph on 3250 specified labels. It is good for $(m,n_m)$ precisely when it is a Moore graph. It is good for $(m,n_m+1)$ precisely when it is obtained from a Moore graph on those labels by removing at most one edge.]

The forward implications are the transfers followed by the two triple classifications. The converse is the cover estimate on page 2 and the observation about losing one edge. As a numerical consequence, for each such $m$, even $R_m (n_m) >= 3250$ implies that a Moore graph exists. Conversely, a certificate of $R_m (n_m) <= 3250$ would sharpen to $R_m (n_m) <= 3249$.

#sub[Lower witnesses]
Work over the field of order 59. Select the point at infinity, $p$ full columns with 60 points each, and $u$ points of the next column. Each selected point has a row of $p+1$ vertices in its closed neighbourhood, and any two rows meet in at most one point. The companion script gives explicit rows and checks these facts and the absence of four-cycles.

For order $N=1+60p+u$, every $m$-set therefore covers at least $m(p+1)-binom(m,2)$ vertices. Taking $p=54$ for $m=3$ and $p=53$ otherwise gives the table by choosing $N$ one below each listed lower bound. In each case $N-m(p+1)+binom(m,2)=n-1$. For example, $m=11$, $n=2673$ uses 53 columns and 30 extra points. The 3211 vertices yield a lower bound of 3212. The Lean files prove the lower bounds by finite-field constructions.

#refnote[Formal sources · #run[TenTests.lean] gives the two classifications. #run[Thirteen.lean] gives the separate last case. The certificate avoids direct enumeration of high-order subsets. The row intersections control every subset of the specified size.]

#pagebreak()
#set text(size:11.7pt)
#set par(leading:0.63em,spacing:0.75em)
#title[07   /   RIGIDITY][One missing edge at thirteen]

#theorem[Theorem 3.][On 3250 labelled vertices, goodness for $(13,2581)$ is equivalent to being a Moore graph of degree 57.]

The last transfer and Theorem 2 permit at most one missing edge. It suffices to show that removing any specified edge $u v$ from a Moore graph violates goodness. We construct a thirteen-set $Q$ containing $u$ which covers exactly 670 points, with $u$ the only point of $Q$ in $P(v)$. The deletion then leaves at least $3250-669=2581$ points uncovered.

#sub[Growing an induced matching]
An independent set of size $h$ has $57h$ incidences outside it. The sum of squares of these outside degrees is $h(h+56)$ by unique common neighbours. Cauchy gives $(57h)^2 <= (3250-h) h (h+56)$ and hence $h<=400$.

Start with $u$ and a neighbour other than $v$. Maintain an induced matching on an even set $S$ with $P(v) inter S={u}$, and with no vertex adjacent to three members of $S$. Write $s=abs(S)$ and let $B$ consist of the points with exactly two neighbours in $S$. Then
$ abs(B)=binom(s,2)-s/2, quad abs(W(S))=58s-s^2/2. $
For $s<=10$, outside $W(S)$, $P(v)$ and the neighbours of $B$, at least $3250-abs(W(S))-58-55 abs(B)>=462$ vertices remain. They include an edge. Add both ends. Neither sees a point in $B$, and they have no common neighbour. This preserves the conditions and gives a twelve-set.

#sub[Choosing the thirteenth vertex]
At $s=12$ we have $abs(B)=60$. Each member of $S$ sees ten members of $B$. For $z$ outside $S$ let $r_z=abs(N(z) inter B)$. The pairs of $S$ reached through these neighbours are disjoint by the four-cycle prohibition. Thus $r_z<=6$, and $r_z<=5$ on $B$ because the pair belonging to $z$ itself is unavailable. There are at most 150 edges within $B$. Counting over $z$ outside $S$ gives
$ sum r_z=3300, quad sum binom(r_z,2)>=binom(60,2)-150-12 binom(10,2)=1080. $
For $1<=r<=6$, $r-1>=binom(r,2)/3$. At least $3238-3300+360=298$ outside points see no member of $B$. Discard $B$ and $P(v)$, leaving at least 180 choices of $z$. Each has at most one neighbour in $S$. The set $P(z)$ meets $W(S)$ in exactly 12 points. Indeed each nonadjacent member of $S$ contributes its unique common neighbour with $z$, and an adjacent member contributes $z$ itself. They are distinct since $z$ neither belongs to nor sees $B$. They exhaust the overlap because every point of $S$ has a mate in $S$. Thus $abs(W(S union {z}))=624+58-12=670$.

*Multiplicity.* Fix the initial mate of $u$. At most 45 of the 57 neighbours of $u$ can be final choices, since ten are in $B$, one is the mate and one is $v$. Exclude them, leaving at least 135 choices with the mate recoverable from $Q$. Each of the 56 mates works, and reversing $u,v$ gives disjoint sets. Thus at least $2 dot 56 dot 135 = 15120$ distinct small sides witness failure, also after further deletions.
#refnote[To exclude the Ramsey value 3250 at this last entry, the additional order 3249 would have to be controlled.]


#pagebreak()
#set text(size:12.4pt)
#set par(leading:0.73em,spacing:0.94em)
#title[08   /   REPRODUCIBILITY][Checking the statements]

#sub[Formal proof]
The companion project is pinned to Lean 4.36.0 and Mathlib 4.36.0. The final clean build compiled all 78 project modules. Nanoda independently accepted the export of 57 named results and their dependencies, totalling 32,840 declarations. The only permitted axioms were propositional extensionality, classical choice and the quotient soundness axiom. Twenty intentionally altered targets failed type checking. Counts refer to distinct kinds of checks and are given separately.

#table(columns:(1.02fr,1.55fr), align:(left,left),
  head([What to inspect],[Declaration in the companion code]),
  [First ten equivalences],[#run[OddStep.ten]],
  [Ten graph classifications],[#run[OddStep.rigid] and #run[OddStep.one_edge]],
  [Rigidity for the last entry],[#run[ThirteenAudit.rigid13]],
  [Multiplicity after a deletion],[#run[ThirteenAudit.many13]],
  [Eleventh equivalence],[#run[OddStep.thirteen_iff]],
  [Lower sides of the table],[#run[OddStep.lower_all] and #run[OddStep.lower13]],
  [Unattainable value 3250],[#run[OddStep.missing_value]],
  [The quadratic threshold],[#run[Band.plane_formula]])

#sub[Checking the finite witnesses]
With Python 3.9 or later, run #run[python3 witnesses.py] to regenerate the eleven graphs and the covering rows. For each graph it checks each pair twice, once for common neighbours and once for row intersection. The total of 114,308,528 pair checks concerns the lower bounds. The upper bounds and equivalences are proved separately in Lean.

#sub[Related work and scope]
#text(size:10.3pt)[
#link("https://github.com/BIOSxDELIRIUM/records-and-proofs/blob/867c291f44230a3e160eee113b1ecaf5785ad417/ramsey-c4-k3n/README.md")[\[1\] BIOS × Delirium. _Ramsey numbers of the four-cycle versus complete bipartite graphs_, version 7, 25 December 2026.] The case with three vertices and 3081 is already present there. The new transfers in this note rely on the first and second triple inputs. The cited version gives an earlier sufficient condition for the separate full-plane family.

#link("https://arxiv.org/abs/2210.09577")[\[2\] V. Faber and J. Keegan. _Existence of a Moore graph of degree 57 is still open_, 2022.] Discussion of a gap in a proposed nonexistence proof.

#link("https://dblp.org/rec/journals/ajc/HarborthM96")[\[3\] M. Harborth and I. Mengersen. _Some Ramsey numbers for complete bipartite graphs_. Australasian Journal of Combinatorics 13 (1996), 119–128.] Earlier work on the family.

#link("https://arxiv.org/abs/2610.04815")[\[4\] P. Stankovski Wagner. _Less is Moore_, 2026.] A complementary algorithmic approach to searching for Moore graphs.
]

#refnote[AI systems assisted in developing and checking this manuscript. The formal certificates do not establish priority, editorial acceptance or the existence of the graph.]
