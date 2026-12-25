# Small Ramsey numbers of the four-cycle versus $K_{2,n}$ and $K_{3,n}$: upper bounds with checked proofs

BIOSxDELIRIUM lab, 24 December 2026. This page belongs to the paper [Ramsey numbers of the four-cycle versus complete bipartite graphs](../ramsey-c4-k3n/README.md), Table 5.

$R(C_4,K_{m,n})$ is the least $N$ such that every graph on $N$ vertices contains a $C_4$ or has a $K_{m,n}$ in its complement. The program `verify.py` proves

| Bound | Cases | With the lower bound |
|---|---|---|
| $R(C_4,K_{3,11})\le22$ | 5 | $R(C_4,K_{3,11})=22$ |
| $R(C_4,K_{3,14})\le26$ | 15 | $R(C_4,K_{3,14})=26$ |
| $R(C_4,K_{3,15})\le27$ | 19 | $R(C_4,K_{3,15})=27$ |
| $R(C_4,K_{2,22})\le32$ | 3 | $R(C_4,K_{2,22})=32$ |

The first value is not new: Arhan Canli published $R(C_4,K_{3,11})=22$ on 19 November 2026, with a SAT proof checked by `cake_lpr` ([repository](https://github.com/arhancanli/quantavane-zarankiewicz-ramsey-cells/tree/ef555f055630e9c8016beea05ee9d1d59d8be10d)). We learned of it on 25 December 2026; until then this page called all four values new. Our proof is a separate one. For the other three values we know of no earlier proof. The bounds of Harborth and Mengersen (1996) are 23, 28, 29 and 33. The lower bounds follow from graphs that the program finds and checks by brute force; the one for $K_{3,15}$ also follows from $R(C_4,K_{1,21})=27$ (Parsons, see Table IVa of the survey of S. P. Radziszowski). On 24 December 2026 the program ran on machines of GitHub, one for each bound: all 42 formulas are unsatisfiable, `drat-trim` verified all 42 proofs, and all four graphs were found ([log](https://github.com/BIOSxDELIRIUM/records-and-proofs/actions/runs/51532096806)). It took between one and forty minutes for a bound.

## The cases

Let $G$ be a graph on $N$ vertices without $C_4$ and without $K_{m,n}$ in its complement. For a set $T$ of $m$ vertices let $U(T)$ be the set of the vertices outside $T$ that have a neighbour in $T$. At most $n-1$ of the $N-m$ vertices outside $T$ are not in $U(T)$. So

$$|U(T)|\ge k=N-m-n+1\quad\text{for all sets }T\text{ of }m\text{ vertices.}\qquad(1)$$

Let $v$ be a vertex of degree $d$ with neighbours $u_1,\dots,u_d$. There is no $C_4$, so the edges inside $N(v)$ form a matching, and every vertex that is not $v$ and not in $N(v)$ has at most one neighbour in $N(v)$. Let $r_i$ be the number of neighbours of $u_i$ other than $v$ and outside $N(v)$. Then $\sum r_i\le N-1-d$, and $u_i$ has degree $r_i+2$ if it is matched and $r_i+1$ if not. The *type* of $v$ is the matching together with the numbers $r_i$. For sets $T$ inside $N(v)\cup\lbrace v\rbrace$ the size of $U(T)$ depends only on the type. Let $\pi$ be the number of elements of $T$ that are matched to a vertex outside $T$.

* $m=2$: $|U(\lbrace v,u_i\rbrace)|=d-1+r_i$ and $|U(\lbrace u_i,u_j\rbrace)|=1+\pi+r_i+r_j$.
* $m=3$: $|U(\lbrace v,u_i,u_j\rbrace)|=d-2+r_i+r_j$ and $|U(\lbrace u_i,u_j,u_l\rbrace)|=1+\pi+r_i+r_j+r_l$.

The program lists all types that satisfy (1). Let $D$ be the set of the degrees that have a type on the list. A type of degree $d$ is removed if a neighbour has a degree outside $D$, or if no type of the degree of that neighbour has a neighbour of degree $d$ that is matched or unmatched in the same way. This is repeated until nothing changes. Every vertex of $G$ has a type on the final list.

Now let $v$ be a vertex of minimum degree. For each type of $v$ whose neighbours have at least the degree of $v$ there is one formula. Its variables say which pairs of vertices are edges. It says: no $C_4$; (1) for all $T$; all degrees are in $D$ and at least $d$; the vertices are numbered such that $v=0$, its neighbours are $1,\dots,d$, then come the further neighbours of $u_1$, those of $u_2$, and so on, then the remaining vertices. Vertices in the same block can still be renumbered. Among all numberings take one with the lexicographically largest adjacency matrix. Then the rows inside a block are in decreasing lexicographic order, if the columns of the two compared vertices are left out. The formula contains these conditions too.

If all formulas are unsatisfiable, $G$ does not exist, and $R(C_4,K_{m,n})\le N$.

## How to check

```
python3 verify.py            all four bounds
python3 verify.py 3 11 22    one bound
```

The program needs Python 3.8+, git, make and a C++ compiler. It downloads and compiles the SAT solver [CaDiCaL](https://github.com/arminbiere/cadical) 2.1.3 and the proof checker [drat-trim](https://github.com/marijnheule/drat-trim). CaDiCaL writes a DRAT proof for every formula, and drat-trim checks it. So the solver does not have to be trusted. What has to be trusted is the argument above, about 150 lines of Python that list the cases and write the formulas, and drat-trim.

As a test the program also runs with $N-1$ in the place of $N$. There it has to find a graph, and it checks this graph from the definition. A mistake that makes the formulas too strong would very likely show here.

A second program of ours, with other lemmas and another encoding, gave the same four bounds. It is not included. Nothing on this page is proved in Lean, and no mathematician has refereed it. AI agents built on Anthropic's Claude models wrote the program and the text.
