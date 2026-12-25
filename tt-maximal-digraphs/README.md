# TT_n-maximal digraphs with few arcs: Zioło's conjecture fails for every n ≥ 4

BIOSxDELIRIUM lab, 25 December 2026.

## The question

A digraph here has no loops and at most one arc from $u$ to $v$; the two arcs $u\to v$ and $v\to u$ may both be present. $TT_n$ is the transitive tournament on $n$ vertices. A digraph *contains* $TT_n$ if some $n$ of its vertices can be ordered $v_1,\dots,v_n$ so that $v_i\to v_j$ is an arc whenever $i\lt j$; other arcs among them do not matter. A digraph is called $TT_n$-maximal if it does not contain $TT_n$, but adding any new arc creates a $TT_n$. Let $\mathrm{sat}(m,n)$ be the least number of arcs of a $TT_n$-maximal digraph on $m$ vertices.

Brown and Harary [BH70] found the largest number of arcs of a $TT_n$-maximal digraph. I. A. Zioło [Z00] studied the least number. As the review of [Z00] in zbMATH (Zbl 0941.05032) reports, she proved

* $\mathrm{sat}(m,3)=2m-3$ for $m\ge3$ (Theorem 4),
* $\mathrm{sat}(n+1,n)=n^2-4$ (Theorem 7),

and conjectured that $\mathrm{sat}(m,n)=(2m-n)(n-2)$ for $3\le n\le m$.

## The answer

**Theorem 1.** For all $n\ge4$ and $m\ge n+2$,

$$\mathrm{sat}(m,n)\le(2m-n)(n-2)-1 .$$

The formula also holds for $m=n$: $\mathrm{sat}(n,n)=n(n-2)$, an easy remark proved below. So, together with the two theorems of Zioło, **the formula $(2m-n)(n-2)$ is correct exactly when $n=3$ or $m\le n+1$**, and too large in all other cases.

**Theorem 2.** Exact values:

| $m$ | $n$ | $\mathrm{sat}(m,n)$ | $(2m-n)(n-2)$ |
|---|---|---|---|
| 6 | 4 | **15** | 16 |
| 7 | 4 | **19** | 20 |
| 8 | 4 | **22** | 24 |
| 7 | 5 | **26** | 27 |

**Theorem 3.** $\mathrm{sat}(m,4)\le4m-10=(2m-4)\cdot2-2$ for every $m\ge8$.

The smallest counterexample, on 6 vertices, is a tournament (every pair of vertices is joined by exactly one arc):

    0→2  0→4  1→0  1→5  2→1  2→4  2→5  3→0  3→1  3→2  4→1  4→3  5→0  5→3  5→4

No four of its vertices form a transitive tournament, and reversing any one arc (that is, adding the opposite arc) creates one. The known values for $n=4$ are now 8, 12, 15, 19, 22 for $m=4,\dots,8$.

## Outer vertices

Take a *core*: a digraph on the vertices $0,\dots,c-1$, and two sets $P,Q$ of core vertices. For $k\ge1$ let $F_k$ be the core together with $k$ *outer* vertices $x_1,\dots,x_k$; each outer vertex has the arcs $p\to x_i$ for $p\in P$ and $x_i\to q$ for $q\in Q$, and there are no arcs between outer vertices. $F_k$ has $c+k$ vertices and $a+k(\lvert P\rvert+\lvert Q\rvert)$ arcs, where $a$ is the number of arcs of the core.

**Lemma A.** Let $n\ge3$. If $F_2$ is $TT_n$-maximal, then $F_k$ is $TT_n$-maximal for every $k\ge1$.

*Proof.* The vertices of a $TT_n$ are pairwise joined, and outer vertices are not. So a $TT_n$ in $F_k$, or in $F_k+e$ for a new arc $e$ that does not join two outer vertices, contains at most one outer vertex, and if $e$ has an outer end, that end is the only one. If $e$ joins $x_i$ and $x_j$, a $TT_n$ in $F_k+e$ that uses $e$ contains $x_i$, $x_j$ and no other outer vertex. All outer vertices have the same neighbours, so any one-to-one map between outer vertices of $F_k$ and of $F_2$, extended by the identity on the core, takes arcs to arcs and non-arcs to non-arcs. Hence:

* $F_k$ contains $TT_n$ if and only if $F_2$ does;
* for a new arc $e$ inside the core, $F_k+e$ contains $TT_n$ if and only if $F_2+e$ does;
* for a new arc $e$ between a core vertex and $x_i$, $F_k+e$ contains $TT_n$ if and only if $F_2+e'$ does, where $e'$ is the same arc with $x_1$ in place of $x_i$;
* for $e=x_i\to x_j$, $F_k+e$ contains $TT_n$ if and only if $F_2+(x_1\to x_2)$ does.

So the conditions for $F_k$ are among the conditions for $F_2$. ∎

## Semicomplete digraphs

A digraph is *semicomplete* if every two vertices are joined by at least one arc. For a semicomplete digraph $D$ let $R$ be the set of its *one-way* arcs: arcs $u\to v$ of $D$ such that $v\to u$ is not an arc. The other pairs are joined in both directions, so $D$ has $N(N-1)-\lvert R\rvert$ arcs if it has $N$ vertices, and the arcs that $D$ lacks are exactly the reverses of the arcs in $R$. A cycle below is a directed cycle.

**Lemma B.** A set $S$ of vertices of a semicomplete digraph $D$ spans a $TT_{\lvert S\rvert}$ if and only if $R$ has no cycle inside $S$.

*Proof.* If $R$ has no cycle inside $S$, order $S$ so that every arc of $R$ inside $S$ goes forward. A pair in $S$ is joined in both directions or by an arc of $R$; in both cases the forward arc is present. Conversely, in an ordering with all forward arcs present, an arc of $R$ cannot go backward, since then its forward reverse would be missing; so $R$ has no cycle inside $S$. ∎

**Lemma C.** Let $D$ be semicomplete with $N$ vertices and $n=N-2$. Then $D$ is $TT_n$-maximal if and only if

* (F) no two vertices meet all cycles of $R$, and
* (S) for every arc $u\to v$ of $R$ there are two vertices $a,b\notin\lbrace u,v\rbrace$ such that $R-a-b-uv$ has no cycle.

*Proof.* By Lemma B, $D$ contains $TT_n$ if and only if some $n$ vertices contain no cycle of $R$, that is, if two vertices meet all cycles of $R$. Adding the missing arc $v\to u$ gives a semicomplete digraph whose set of one-way arcs is $R-uv$. If $D$ satisfies (F), the new $TT_n$ must avoid two vertices $a,b$ that meet all cycles of $R-uv$; they are different from $u$ and $v$, since removing $u$ or $v$ removes $uv$ as well and (F) would be violated. ∎

**Lemma D (subdivision).** Let $R$ satisfy (F) and (S), let $u\to v$ be an arc of $R$, and let $R'$ be obtained by replacing $u\to v$ by the path $u\to w\to v$ through a new vertex $w$. Then $R'$ satisfies (F) and (S). Every set of old vertices that meets all cycles of $R$ meets all cycles of $R'$.

*Proof.* The cycles of $R'$ are the cycles of $R$, with $u\to v$ replaced by $u\to w\to v$ where it occurs. So a set of old vertices meets all cycles of $R'$ if and only if it meets all cycles of $R$; and if two vertices $w,b$ met all cycles of $R'$, then $u$ and $b$ would meet all cycles of $R$ (if $b=u$, so would $u$ with any second vertex), against (F). This proves (F) and the last statement. For (S): for the arcs $u\to w$ and $w\to v$ take the pair $a,b$ of the arc $u\to v$ of $R$; a cycle of $R'-a-b$ that avoids $u\to w$ (or $w\to v$) avoids $w$, so it is a cycle of $R-a-b-uv$, and there is none. For any other arc $e$ of $R'$ take the pair $a,b$ of $e$ in $R$; a cycle of $R'-a-b-e$ gives a cycle of $R-a-b-e$. ∎

**Lemma E (a vertex that can be doubled).** Let $D$ be semicomplete with $N$ vertices, satisfying (F) and (S), let $z$ be a vertex, and suppose three vertices other than $z$ meet all cycles of $R$. Let $F_k$ be $D$ together with $k-1$ copies of $z$, each with the same arcs as $z$, and no arcs among $z$ and its copies. Then $F_k$ is $TT_{N-2}$-maximal for every $k\ge1$.

*Proof.* Use Lemma A with the core $D-z$ and the outer vertex $z$; that $z$ is joined to some core vertices in both directions only means that $P$ and $Q$ overlap. $F_1=D$ is $TT_n$-maximal by Lemma C. By the equivalences in the proof of Lemma A, taken with $k=1$, $F_2$ does not contain $TT_n$, and every new arc of $F_2$ that does not join $z$ and its copy $z'$ creates a $TT_n$. It remains to treat the arc $z\to z'$ (the arc $z'\to z$ is the same by symmetry). Let $B$ be three vertices other than $z$ that meet all cycles of $R$, and $S=V(F_2)-B$; it has $n$ vertices and contains $z$ and $z'$. In $F_2$ itself $S$ spans no $TT_n$, because $z$ and $z'$ are not joined; in $F_2+zz'$ all pairs in $S$ are joined. Order $S-z'$ so that the arcs of $R$ go forward, which is possible, and put $z'$ right after $z$. The one-way arcs at $z'$ copy those at $z$, and $z\to z'$ goes forward; so all one-way arcs inside $S$ go forward, and $S$ spans a $TT_n$ by the argument of Lemma B. ∎

## Proof of Theorem 1

*Case* $n\ge5$. Let $D_5$ be the semicomplete digraph on $\lbrace0,\dots,6\rbrace$ whose one-way arcs are the 16 arcs

    0→3  0→5  1→0  1→2  2→0  2→4  2→6  3→2  3→4  4→5  4→6  5→1  5→6  6→0  6→1  6→3

and whose other five pairs $\lbrace0,4\rbrace,\lbrace1,3\rbrace,\lbrace1,4\rbrace,\lbrace2,5\rbrace,\lbrace3,5\rbrace$ are joined in both directions; it has $42-16=26$ arcs. It satisfies (F), (S) and the condition of Lemma E for $z=6$:

* (F): for each pair, a cycle of $R$ that avoids it: 01: 2632; 02: 3463; 03, 04, 05: 1261; 06: 12451; 12, 13: 0560; 14, 15, 16, 45, 46, 56: 0320; 23, 24, 26, 34, 36: 0510; 25: 3463; 35: 1261.
* (S): for each arc, the pair $a,b$ and an ordering of the other five vertices in which the remaining arcs of $R$ go forward: 0→3: 16, 32045; 0→5: 13, 24560; 1→0: 26, 03451; 1→2: 03, 24561; 2→0: 16, 03245; 2→4: 06, 34512; 2→6: 04, 56132; 3→2: 16, 20345; 3→4: 02, 45613; 4→5: 06, 35124; 4→6: 25, 61034; 5→1: 06, 13245; 5→6: 13, 24605; 6→0: 13, 20456; 6→1: 35, 12460; 6→3: 01, 32456.
* Lemma E: $\lbrace0,1,3\rbrace$ meets all cycles; the arcs of $R$ among $2,4,5,6$ go forward in the order 2, 4, 5, 6.

For $n\ge6$ let $D_n$ be obtained from $D_{n-1}$ by subdividing the arc of the path from 0 to 3 that ends in 3, as in Lemma D, with the new vertex $n+1$: the one-way arcs $0\to3$ of $D_5$ become the path $0\to7\to8\to\dots\to n+1\to3$, the pair $\lbrace0,3\rbrace$ and all pairs with a new vertex, other than the arcs of this path, are joined in both directions, and the other 15 one-way arcs stay. By Lemmas C and D, $D_n$ is a $TT_n$-maximal digraph on $N=n+2$ vertices with $\lvert R\rvert=n+11$, so with

$$(n+2)(n+1)-(n+11)=n^2+2n-9=(n+4)(n-2)-1$$

arcs, and $\lbrace0,1,3\rbrace$ still meets all cycles. The vertex 6 has 6 one-way arcs in $D_5$ and gets one pair joined in both directions from each new vertex, so it has $6+2(n-5)=2(n-2)$ arcs in $D_n$. By Lemma E, adding $k-1$ copies of the vertex 6 gives a $TT_n$-maximal digraph on $m=n+1+k$ vertices with

$$n^2+2n-9+2(k-1)(n-2)=(2m-n)(n-2)-1$$

arcs, for every $k\ge1$, that is, for every $m\ge n+2$.

*Case* $n=4$. Family A of the next section gives $4m-9=(2m-4)\cdot2-1$ arcs for every $m\ge6$. ∎

$D_5$ is the digraph $F_1$ of family C below, and $D_6$ was also found independently by a SAT search among semicomplete digraphs.

## The families for n = 4 and 5

| family | $n$ | $c$ | arcs of the core | $P$ | $Q$ | arcs of $F_k$ | valid for |
|---|---|---|---|---|---|---|---|
| A | 4 | 5 | 0→1 0→2 1→2 1→4 2→3 2→4 3→0 3→1 3→4 4→0 4→3 | {0,4} | {2,3} | $4m-9$ | $m\ge6$ |
| B | 4 | 7 | 0→1 0→2 0→5 1→3 1→5 2→1 2→3 2→4 3→0 3→5 3→6 4→3 4→6 5→2 5→4 5→6 6→0 6→2 | {2,6} | {0,3} | $4m-10$ | $m\ge8$ |
| C | 5 | 6 | 0→3 0→4 0→5 1→0 1→2 1→3 1→4 2→0 2→4 2→5 3→1 3→2 3→4 3→5 4→0 4→1 4→5 5→1 5→2 5→3 | {2,4,5} | {0,1,3} | $6m-16$ | $m\ge7$ |

Here $m=c+k$. By Lemma A each family needs one finite check, of $F_2$; `verify.py` checks $F_1$, $F_2$ and $F_3$ from the definition. Family B proves Theorem 3, and its $F_1$ gives $\mathrm{sat}(8,4)\le22$.

## The remark on m = n

$\mathrm{sat}(n,n)=n(n-2)$ for $n\ge3$. Let $D$ be $TT_n$-maximal on $n$ vertices. If two vertices $u,v$ are not joined, then every new arc creates a $TT_n$ on all vertices, which needs every pair joined; so the only missing arcs are $u\to v$ and $v\to u$, and $D$ has $n(n-1)-2\ge n(n-2)$ arcs. Otherwise $D$ is semicomplete, and by Lemma B it is $TT_n$-maximal if and only if $R$ has a cycle and $R-e$ has none for every arc $e$ of $R$. Then every arc of $R$ lies on every cycle, so $R$ is one cycle, of length at most $n$, and $D$ has at least $n(n-1)-n$ arcs. A directed Hamiltonian cycle as $R$ attains this.

## The lower bounds of Theorem 2

They were found by a SAT solver. For given $m,n,K$, `verify.py` writes, from the definition, clauses that are satisfiable if and only if there is a $TT_n$-maximal digraph on $m$ vertices with at most $K$ arcs whose $0/1$ vector of arcs, in a fixed order of the ordered pairs, is not larger than the vector of the same digraph with any two vertices exchanged. Every digraph has a relabeling of this kind, the one with the lexicographically smallest vector, so the extra condition loses nothing. The clauses:

* no $TT_n$: for every ordered $n$-tuple of distinct vertices, one of its forward arcs is missing;
* maximality: for every ordered pair $(u,v)$, the arc $u\to v$ is present, or for some ordered $n$-tuple that contains $u$ before $v$ all forward arcs other than $u\to v$ are present;
* at most $K$ arcs, by a sequential counter;
* the order condition, for each of the $\binom m2$ exchanges, by a chain of "equal so far" variables.

For $(m,n,K)=(6,4,14)$, $(7,4,18)$, $(8,4,21)$ and $(7,5,25)$ CaDiCaL found these clauses unsatisfiable and wrote step-by-step refutations (LRAT). `verify.py` checks every step by unit propagation; nothing it reads from `points/` is trusted. The refutation for $(6,4,14)$ is stored in `points/`; the other three are larger, and `verify.py --run` finds them again with CaDiCaL and checks every step. Each of the four refutations was also accepted by the separate checker `lrat-check`.

As calibration, the same clauses reproduce both theorems of Zioło for $m\le6$ ($\mathrm{sat}(m,3)=2m-3$ for $m=3,\dots,6$, $\mathrm{sat}(5,4)=12$, $\mathrm{sat}(6,5)=21$) and $\mathrm{sat}(n,n)=n(n-2)$ for $n=4,5$; these refutations are in `points/` too. As controls, each digraph that attains a value, relabeled to its smallest form, satisfies the clauses with $K$ equal to its number of arcs, and a refutation with one step left out is refused.

## How to check

    python3 tt-maximal-digraphs/verify.py           a few seconds, standard library only
    python3 tt-maximal-digraphs/verify.py --run     also sat(7,4) > 18, sat(8,4) > 21 and sat(7,5) > 25; needs CaDiCaL, a few minutes

The program checks from the definition the tournament above, the families A, B, C with $k=1,2,3$, the conditions (F), (S) and the condition of Lemma E for $D_5$, the digraphs $D_n$ with $k=1,2,3$ copies for $n=5,\dots,10$ (with a second, independent test for $TT_n$ by Lemma B, and with both tests for small cases), and the stored refutations.

## What we do not claim

* We have not seen the paper [Z00] itself; the statements of its theorems and of the conjecture are taken from the zbMATH review. That the clauses reproduce both of its theorems supports our reading of the definitions (arcs in both directions allowed, $TT_n$ as a subdigraph, not necessarily induced).
* We do not know $\mathrm{sat}(m,n)$ in general, nor whether $\mathrm{sat}(m,n)-2(n-2)m$ stays bounded as $m$ grows.
* We found no earlier counterexample: searches of zbMATH (no paper cites [Z00]), arXiv, Crossref, DataCite, Zenodo, GitHub and the Left to Solve registry of open problems found nothing on this conjecture. That is not a proof that nobody has done it.
* No proof assistant was used. Theorem 1 rests on the lemmas above and on the finite data of $D_5$, which can be checked by hand; Theorem 2 rests on `verify.py`.

## Sources

[BH70] W. G. Brown and F. Harary, Extremal digraphs, in: Combinatorial Theory and its Applications, Colloq. Math. Soc. János Bolyai 4 (1970), 135–198. Zbl 0209.28501.

[Z00] I. A. Zioło, $TT_n$-maximal digraphs of the minimum size, Discrete Mathematics (2000). doi:10.1016/S0012-365X(99)00193-4. Zbl 0941.05032.
