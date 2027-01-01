"""Common tools: girth by breadth-first search, and the definition of a potential t-subgraph."""
from collections import deque

def girth(adj):
    """Length of a shortest cycle (None if there is none). adj: list of sets."""
    best = None
    for s in range(len(adj)):
        dist, parent, queue = {s: 0}, {s: -1}, deque([s])
        while queue:
            u = queue.popleft()
            if best is not None and 2 * dist[u] >= best: break
            for w in adj[u]:
                if w not in dist: dist[w] = dist[u] + 1; parent[w] = u; queue.append(w)
                elif parent[u] != w:
                    c = dist[u] + dist[w] + 1
                    if best is None or c < best: best = c
    return best

def is_potential(adj, branches, k):
    """Smith and Montemanni, Symmetry 16 (2024) 1563, Definition 2: t branch vertices of degree k - 1, each adjacent to its own set of
    k - 1 further vertices, all of these have degree t, and the girth is 5."""
    t = len(branches); B = set(branches); leaves = [v for v in range(len(adj)) if v not in B]
    assert all(v not in adj[v] for v in range(len(adj))) and all(v in adj[w] for v in range(len(adj)) for w in adj[v])
    return (len(B) == t and all(len(adj[b]) == k - 1 and not adj[b] & B for b in branches) and len(leaves) == t * (k - 1)
            and all(len(adj[v]) == t and len(adj[v] & B) == 1 for v in leaves) and girth(adj) == 5)
