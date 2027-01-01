"""The graph with 62873 edges contains a graph as in Theorem 6: keep the tree and the edges between points and lines.
Numbering: 0 is the root, 1..57 the branches, the leaves of branch k are 58 + 56 (k - 1) + i, points for i < 28 and lines for i >= 28."""
import os, sys
here = os.path.dirname(os.path.abspath(__file__)); L = open(os.path.join(here, "..", "data", "graph3250_with_tree.txt")).read().split()
E = [(int(a), int(b)) for a, b in zip(L[2::2], L[3::2])]; point = lambda v: (v - 58) % 56 < 28; deg = [0] * 3250; kept = inner = 0
for a, b in E:
    a, b = min(a, b), max(a, b)
    if a >= 58 and point(a) == point(b): inner += 1; continue
    assert a >= 58 or (a == 0 and b <= 57) or (a >= 1 and b >= 58 and (b - 58) // 56 == a - 1), "an edge outside the tree"
    kept += 1; deg[a] += 1; deg[b] += 1
ok = kept == 59109 and deg[:58] == [57] * 58 and set(deg[58:]) == {36} and kept + inner == len(E) == 62873
print(f"{kept} edges of the tree and between points and lines, every leaf has degree 36 in this part; {inner} further edges"); print("AUGMENTED GRAPH", "PASSED" if ok else "FAILED"); sys.exit(not ok)
