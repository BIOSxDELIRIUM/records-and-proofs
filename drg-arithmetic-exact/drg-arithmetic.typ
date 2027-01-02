#set document(title: "What arithmetic can exclude for distance-regular graphs", author: "BIOS × Delirium Research Lab")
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
#set page(paper:"a4", margin:(top:22mm,bottom:20mm,left:23mm,right:23mm),
  header:context [#set text(font:sans,size:8.5pt,fill:grey)
    #text(weight:"bold",fill:dark)[BIOS × DELIRIUM] #h(5pt) / #h(5pt) Algebraic graph theory
    #h(1fr) Research note #h(5pt) · #h(5pt) 2 January 2027
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    What arithmetic can exclude for distance-regular graphs #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10pt,lang:"en",fill:ink)
#set par(justify:true,leading:0.64em,spacing:0.84em)
#set math.equation(numbering:none)
#show math.equation.where(block:true):set block(above:0.75em,below:0.75em)
#show link: set text(fill:accent)
#let sec(t) = block(above:1.45em,below:0.6em,sticky:true)[#text(font:sans,weight:"bold",size:12.5pt,fill:dark,t)]
#let theorem(a,b) = block(breakable:false,width:100%,fill:light,inset:(x:11pt,y:9pt),stroke:(left:2pt+accent),above:10pt,below:11pt)[#text(fill:accent,weight:"bold")[#a] #b]
#let proof(body) = [#text(style:"italic")[Proof.] #body #h(1fr) $square$]
#let run(body)=text(font:"Menlo",size:8.5pt,fill:dark,body)
#let head(..args) = table.header(..args.pos().map(t=>table.cell(fill:dark)[#text(font:sans,weight:"bold",size:9pt,fill:white,t)]))
#set table(stroke:(x:none,y:0.48pt+linec),align:left+horizon,inset:(x:6pt,y:4.6pt))
#show table: set par(justify:false)
#let ang(x)=$chevron.l #x chevron.r$
#let Md(k)=$thick (mod #k)$

#label[ALGEBRAIC GRAPH THEORY   /   INTEGRAL LATTICES]
#v(6pt)
#text(size:23pt,fill:dark,weight:"semibold",hyphenate:false)[What arithmetic can exclude for#linebreak()distance-regular graphs]
#v(2pt)
#text(size:13pt,fill:grey)[An exact procedure, and the answer for the arrays with integral eigenvalues in the tables of Brouwer, Cohen and Neumaier]
#v(8pt)
Replace the lattice $ZZ^N$ on which the distance matrices of a distance-regular graph act by an arbitrary positive definite unimodular lattice, and keep the identities of the association scheme and the parities. For strongly regular graphs and for antipodal covers of complete graphs the existence of such a lattice has been decided in closed form @reach @covers. Here we give a procedure that decides it exactly for every symmetric association scheme with integral eigenvalues: at each prime, a lattice is enlarged by one vector at a time, and if it gets stuck before it is unimodular, there is no local lattice at all. We run it on all 445 intersection arrays with integral eigenvalues in the tables of @bcn (diameters 3 and 4, at most 4096 vertices). Exactly 12 are excluded, and each of them was already known not to exist. For the other 433 arrays such a lattice exists. So on these 445 arrays identities, integrality and parities give no new exclusion; for ${27,16,9;thin 1,3,12}$, known not to exist because it would be a Terwilliger graph @bcn[§1.16], they give a new reason.

#sec[1. Results]
_Setting._ A symmetric association scheme on $N$ points with relations $A_0=I,A_1,...,A_d$, valencies $k_i$, intersection numbers $p^h_(i j)$, integral eigenvalues $P_i (t)$ ($P_i (0)=k_i$) and multiplicities $m_t$, $m_0=1$. We assume the handshake conditions: $N k_i$ and $k_h p^h_(h l)$ are even for $h,l>=1$. Let $Lambda$ be the span of the $A_i$ and $gamma_0 (a)$ the coefficient of $A_0$ in $a in Lambda$.

_Definition._ A _scheme lattice_ is a positive definite unimodular lattice $L$ of rank $N$ with self-adjoint endomorphisms $A_i$ that multiply as in the scheme, and a primitive $j in L$ with $j dot j=N$, such that $sum A_i x=(x dot j)j$, the eigenspaces $V_t$ have dimension $m_t$, and
$ y dot a y equiv gamma_0 (a)(y dot j) Md(2) quad "for all" y in L, a in Lambda. quad quad (1) $
For $a=A_0$ this says $y dot y equiv y dot j$, for $a=A_i$, $i>=1$, that $y dot A_i y$ is even. A scheme gives $ZZ^N$ with $j=(1,...,1)$, and a scheme lattice with $L tilde.equiv ZZ^N$ comes from a scheme @covers. Over $ZZ_p$ the same axioms without positivity define a _local scheme lattice_.

#theorem([Theorem A.],[For every symmetric association scheme with integral eigenvalues, the existence of a scheme lattice is decided by a finite computation: the local–global principle of Section 5 and, at each prime, the enlargement of Proposition 2 from a starting lattice given by Lemma 3.])

#theorem([Theorem B.],[Among the 445 arrays with integral eigenvalues in the tables of @bcn (diameters 3 and 4; 1414 arrays in all), a scheme lattice exists for all but 12, listed in Table 1. For each of the other 433 the program gives a certificate: a local scheme lattice at every prime dividing $2 det P$, with classes $D_t$ as in Section 5. Each certificate was checked from scratch by two programs written independently.])

#figure(table(columns:(auto,auto,auto,1fr),head([array],[$N$],[test @pk],[known not to exist because]),
 [${14,10,3;1,5,12}$],[50],[fails],[Krein conditions or absolute bound],
 [${21,16,10,1;1,2,16,21}$],[300],[fails],[Krein conditions or absolute bound @pk],
 [${154,150,15,1;1,15,150,154}$],[1850],[fails],[Krein conditions @pk],
 [${30,22,9;1,3,20}$, ${40,33,3;1,3,30}$],[350, 525],[fails],[Plummer 2026 @nonex],
 [${90,60,12;1,12,72}$, ${112,77,16;1,16,88}$],[616, 750],[fails],[@bcn[Thm. 4.4.4], see @nonex],
 [${78,77,65,8;1,13,70,78}$],[1014],[fails],[halved graph complement srg(507,44,1,4), Kovaľ @nonex],
 [${39,30,4;1,5,36}$],[300],[fails],[distance-3 graph srg(300,26,4,2), none @btab],
 [${25,24,2,1;1,2,24,25}$],[352],[fails],[folded graph srg(176,25,0,4), none @btab],
 [${15,14,14,11;1,1,4,15}$],[1500],[fails],[halved graph srg(750,210,55,60), none @btab],
 [${27,16,9;1,3,12}$],[280],[passes],[Terwilliger graph @bcn[§1.16], @nonex]),
 caption:[The arrays with integral eigenvalues in @bcn for which no scheme lattice exists. "Test" is the 2-adic test of @pk[Thm. 2.1], applied to all rational sums of idempotents.])

_What is new and what is not._ All 12 arrays were known not to exist. Three of them are not in Brouwer's list of nonexistent arrays @nonex and not in @pk, but a derived strongly regular graph is marked nonexistent in Brouwer's table @btab, and the test of @pk[Thm. 2.1] fails for them (for ${39,30,4;1,5,36}$ the sum $E_0+E_(-1)=(59A_0-A_1-A_2+14A_3)\/150$ gives $t=2$ against $m+1-Delta equiv 0$). New to our knowledge are the exact procedure, the fact that it finds nothing beyond these 12 among the 445 arrays, and the arithmetic reason for ${27,16,9;1,3,12}$. 68 arrays of Brouwer's list of nonexistent arrays @nonex have a scheme lattice: they are excluded by arguments of another kind. Theorem B settles no open case: its 12 exclusions were known, and a scheme lattice does not show that a graph exists.

#sec[2. The enlargement lemma]
Fix a prime $p$. The rows $(P_i (t))_i$ fall into classes modulo $p$. $Lambda times.o ZZ_p$ is the product of local rings $Lambda_B$, one for each class $B$, with residue field $FF_p$, on which $a$ acts by $chi_B (a)$, its eigenvalue mod $p$ on $V_t$, $t in B$. The block idempotents are self-adjoint, so $L=perp_B e_B L$, and $L$ is a local scheme lattice iff each $e_B L$ is one in $W_B=perp_(t in B)V_t$ (with $j$ only in the block $B_0$ of $0$). Call a $Lambda$-stable lattice $M subset W_B$ _good_ if it is integral, satisfies (1), and, if $B=B_0$, contains $x$ with $x dot j=1$.

#theorem([Lemma 1.],[Let $M$ be good and let a local scheme lattice $L$ exist in $W_B$. Then $L'=(L inter M^\#)+M$ is a local scheme lattice with $M subset L' subset M^\#$.])
#proof[$L'$ is $Lambda$-stable because $M^\#$ is. Its dual is $(L+M) inter M^\# = (L inter M^\#)+M=L'$ by the modular law. For $y in L inter M^\#$, $m in M$: $(y+m) dot a(y+m)=y dot a y+m dot a m+2 y dot a m$ with $y dot a m in ZZ_p$, so (1) holds. If $B=B_0$, then $j=J x in L'$ is primitive since $x dot j=1$.]

#theorem([Proposition 2.],[Let $M$ be good. Call $v in M^\# without M$ _admissible_ if $p v in M$, $(a-chi_B (a))v in M$ for all $a in Lambda$, and $v dot v in ZZ_p$ (for $p$ odd), respectively $v dot a v equiv gamma_0 (a)(v dot j) Md(2)$ for all $a$ (for $p=2$). Then $M+ZZ_p v$ is good. Add admissible vectors as long as there are any. This stops, and it ends with a unimodular lattice if and only if a local scheme lattice exists in $W_B$.])
#proof[$M+ZZ_p v$ is stable, integral and satisfies (1), because $v dot M subset ZZ_p$ and $v dot a m=a m dot v in ZZ_p$. The index grows by $p$ inside $M^\#$, so the process stops. If it stops at a non-unimodular $M$ and some $L$ exists, Lemma 1 gives $L'$ with $M subset.neq L' subset M^\#$. The finite $Lambda_B$-module $L'\/M$ contains a simple submodule $tilde.equiv FF_p$, generated by some $v in L'$ with $p v in M$ and $(a-chi_B (a))v in M$; since $v in L'$, it is admissible.]

#sec[3. Starting lattices]
#theorem([Lemma 3.],[(a) If $B != B_0$, any orthogonal sum of integral lattices $M_t subset V_t$, for $p=2$ even ones, is good. (b) Let $B=B_0$, $T=B without {0}$. Good lattices exist iff there are $q_t in QQ_p$, each $q_t=0$ or represented by $V_t$, such that $phi(A_i)=k_i\/N+sum_(t in T)P_i (t)q_t$ is in $ZZ_p$ for all $i$ and, for $p=2$, $phi(A_i) equiv delta_(i 0) Md(2)$. The choice $q_t=m_t\/N$ satisfies the congruences; so good lattices exist if $m_t>=4$ for all $t in T$.])
#proof[(a) $y dot a y=sum chi_t (a)y_t dot y_t$. (b) If $M$ is good, take $x in M$ with $x dot j=1$ and $q_t=x_t dot x_t$; then $x_0=j\/N$ and $phi(a)=x dot a x$. Conversely take $x=j\/N+sum x_t$ with $x_t dot x_t=q_t$. Then $Lambda x$ is integral, and for $y=a x$, $a=sum alpha_i A_i$: $y dot a' y=phi(a^2 a') equiv sum alpha_i phi(A_i^2 a') equiv sum alpha_i gamma_0 (A_i^2 a') Md(2)$, using $a^2 equiv sum alpha_i^2 A_i^2 Md(2 Lambda)$ and $phi(A_h) equiv delta_(h 0)$. For $a'=A_l$, $l>=1$, $gamma_0 (A_i^2 A_l)=k_i p^i_(i l)$ is even; for $a'=A_0$ it is $k_i$, and $sum alpha_i k_i=y dot j$. So $Lambda x$, plus even lattices in the orthogonal complements of the $x_t$, is good. For $q_t=m_t\/N$, $phi(a)=gamma_0 (e a)$ with $e=e_(B_0) in Lambda times.o ZZ_p$, which is integral, and for $p=2$, $gamma_0 (e A_i) equiv sum_l epsilon_l^2 gamma_0 (A_l^2 A_i) equiv delta_(i 0)$ where $e=sum epsilon_l A_l$. A form of dimension $>=4$ over $QQ_p$ represents every nonzero number.]
The admissible $q$ form a coset $q_0+Y$, where $Y$ is $s$ times the dual of the span of the vectors $(P_i (t))_(t in T)$, $s=2$ for $p=2$ and $s=1$ otherwise. $Y$ contains $s ZZ_p^T$, so only the balls $(q_0+y)_t+s ZZ_p$, $y in Y\/s ZZ_p^T$, matter: a ball that contains 0 gives $q_t=0$; otherwise it has one valuation and at most four square classes. By Lemma 1 any good start gives the same answer.

#sec[4. Odd primes, and small forms]
#theorem([Corollary 4.],[Let $p$ be odd. A local scheme lattice exists in $W_B$ iff $W_B$ contains a unimodular $ZZ_p$-lattice and a good lattice exists in $W_B$ (the latter is automatic for $B!=B_0$, and for $B=B_0$ it is Lemma 3 b).])
#proof[Let $M$ be good and stuck, and $S subset M^\#\/M$ the socle. No $v in S without 0$ is admissible, so $p(v dot v)$ mod $p$ is anisotropic, hence nondegenerate on $S$, $M^\#\/M=S perp S^perp$, and $S^perp=0$ because its socle lies in $S inter S^perp$. So $M=M_1 perp M_2^((p))$ with $M_1,M_2$ unimodular and $M_2$ anisotropic mod $p$ ($M_2^((p))$: the form of $M_2$ times $p$). The second residue form of $W_B$ is the class of $M_2$ mod $p$, which is 0 if $W_B$ contains a unimodular lattice; an anisotropic form of class 0 is 0.]
For $B=B_0$ the second condition matters when some $m_t<=3$ (for example $3K_3$ at $p=3$). In the computation each $V_t$, or for $B=B_0$ the orthogonal complement of $x_t$ in $V_t$, is split into an anisotropic part, with lines of norm a unit or $p$ times a unit ($4u$ or $2u$, $u$ odd, for $p=2$), and a hyperbolic rest, which carries an even unimodular lattice. That rest is an orthogonal summand of the good start and stays one, so the enlargement runs on a lattice of rank at most $|B|+4|B|$. The rest must not be dropped from $W_B$.

#sec[5. The global step]
As in @covers[Lemma 1]: a scheme lattice exists iff there are positive square-free $D_1,...,D_d$ composed of primes dividing $2 det P$, with $N product D_t$ a square, and for each such $p$ a local scheme lattice with $d(V_t)=D_t$ in $QQ_p^*\/QQ_p^(*2)$ and $product_p c_p (V_t)=1$ for all $t$. The program runs through all such $D$, and for each through the Hasse symbols: at odd $p$ by Corollary 4, at $p=2$ by Proposition 2.

#sec[6. The array {27,16,9; 1,3,12}]
Here $N=280$, the eigenvalues are $27,13,3,-3$ with multiplicities $1,27,63,189$, and the bad primes are 2, 5, 7. At 7 the rows split as ${27,13},{3},{-3}$, so $V_3$ (the eigenspace of $3$) is alone in its block and $v_7 (D_3)$ is even. At 5 it shares a block with $V_(13)$. So the odd part of $D_3$ is 1 or 5, which is $equiv 1 Md(4)$. At 2 all four rows agree modulo 2, and Proposition 2, run for all $16^3$ choices of determinant classes and Hasse symbols of the three eigenspaces, finds local scheme lattices only when $d(V_3) in {6,14}$ (128 of the 4096 choices), that is, $v_2 (D_3)$ odd and odd part $equiv 3 Md(4)$. This contradicts the above. The single-sum test of @pk does not see this: $E_3=(9A_0+A_1-A_2+A_3)\/40$, and $v_2 (40)=3$ is too large for it; the obstruction comes from gluing all four eigenspaces at 2.

#sec[7. Checks]
The program #run[check/exact.py] (Python 3, standard library, exact arithmetic) decides each of the 445 arrays; every certificate it finds is verified from scratch with explicit matrices (unimodularity, stability, self-adjointness, (1), $j$, determinants, Hasse symbols, product formula). The 433 certificates are in #run[data/certificates.jsonl]. A second checker, #run[check/check_certs.py], was written by another model family (Gemini 4 Neon) from a specification alone, computes all parameters from the array itself and accepts all 433. Given 180 modified certificates, both checkers rejected the same 179; the remaining one is again a valid certificate. An exclusion has no certificate. For 11 of the 12 the test of @pk fails also in an earlier, separate program of ours; for the twelfth, ${27,16,9;1,3,12}$, the computation at 2 in Section 6 was repeated by a separate program in PARI/GP (#run[check/drg27_local.gp], with Hilbert symbols, Smith forms and kernels from PARI), which finds local scheme lattices for the same 128 of the 4096 choices and verifies each of them. As a positive control the procedure finds a certificate for all 224 known distance-regular graphs with integral eigenvalues of a list of classical families (Hamming, Johnson and others), as it must, since $ZZ^N$ is one. Among the 445 arrays, on all that this earlier program decides (by the test of @pk and explicit gluing) there is no disagreement. The reasoning of Sections 2–4 and the PARI/GP program were read by the same other model family, which found two gaps in an earlier version of Section 4; both are corrected here.

#v(4pt)
#text(size:9pt,fill:grey)[The result, the proof and the programs were developed with the AI systems Claude Opus 5.6 and Claude Opus 5.5 (Anthropic). A reader model of another family checked the proofs and wrote the second checker. No human referee has read the note yet.]

#v(6pt)
#set text(size:9pt)
#bibliography("refs.yml",title:text(font:sans,size:12.5pt,fill:dark)[References],style:"ieee")
