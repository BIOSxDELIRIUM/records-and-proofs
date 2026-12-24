#!/usr/bin/env python3
"""Writes ClosedCycles/Data*.lean: the search of verify.py as a list of numbers. Nothing here is trusted, the kernel repeats every step.

A set of indices is a vector v in F_2^14, a set of vectors a number with 2^14 bits. F holds vectors whose sum of labels is known not to be 0.
Question c < 14: which label is the sum along the edge {c, c+1}? Question 14 + q: along which edge is label q the sum? Either way there are 14
possible answers j, and answer j says that the sum over rel(c, j) is 0. The digits of a node (5 bits each, the first one lowest): c + 1, then
for every answer that F does not exclude j + 1 and the digits of the next node, then 0. Digit 31 and two more digits: node number so-and-so
of the list, refuted in a theorem of its own."""
import os, sys
sys.setrecursionlimit(10000)
N = 14
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHUNK = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
FILES = 8
M = []
for b in range(N):
    m = (1 << (1 << b)) - 1
    for c in range(b + 1, N):
        m |= m << (1 << c)
    M.append(m)


def tr(F, b):
    return (F & M[b]) << (1 << b) | F >> (1 << b) & M[b]


def bits(c, j):
    return (c, (c + 1) % N, j) if c < N else (j, (j + 1) % N, c - N)


def rel(c, j):
    a, b, e = bits(c, j)
    return 1 << a ^ 1 << b ^ 1 << e


def add(F, c, j):
    a, b, e = bits(c, j)
    return F | tr(tr(tr(F, a), b), e)


J = (1 << N) - 1
F0 = 0
for i in range(N):
    for k in range(N):
        e = lambda i: 1 << i ^ 1 << (i + 1) % N
        for v in [1 << i] + ([1 << i ^ 1 << k, e(i) ^ e(k)] if i != k else []):
            F0 |= 1 << v | 1 << (v ^ J)
REL = [[rel(c, j) for j in range(N)] for c in range(2 * N)]
Q = [sum(1 << r for r in set(REL[c])) for c in range(2 * N)]
nodes = 0
big = []                                                          # (F, digits)


def go(F, done):
    """The digits of the refutation and the number of its nodes."""
    global nodes
    nodes += 1
    best = None
    for c in range(2 * N):
        if done >> c & 1:                                         # this question is answered
            continue
        n = (Q[c] & ~F).bit_count()
        if best is None or n < best[0]:
            best = (n, c)
            if n == 0:
                break
    c = best[1]                                                   # without an unanswered question there would be a closed labeling
    out, size = [c + 1], 1
    for j in range(N):
        if not F >> REL[c][j] & 1:
            G = add(F, c, j)
            i, q = (c, j) if c < N else (j, c - N)
            d, s = go(G, done | 1 << i | 1 << N + q)
            if s + size > CHUNK and s > CHUNK // 4:
                big.append((G, d))
                k = len(big) - 1
                d, s = [31, k & 31, k >> 5], 1
            out += [j + 1] + d
            size += s
    return out + [0], size


num = lambda d: "0x%x" % (sum(x << 5 * i for i, x in enumerate(d)) | 1 << 5 * len(d))
top, s = go(F0, 0)
print("nodes", nodes, "theorems", len(big) + 1, "digits", sum(len(d) for _, d in big))
HEAD = "module\n\npublic import ClosedCycles.Check\n\n/-! The search, written by `tools/generate.py` -/\n\n@[expose] public section\n\nnamespace ClosedCycles\n"


# a refuted node may use other refuted nodes with smaller numbers: K k = the first k of them
with open(ROOT + "/ClosedCycles/Nodes.lean", "w") as f:
    f.write(HEAD)
    for k, (F, d) in enumerate(big):
        f.write("\n/-- Refuted set number %d. -/\ndef F%d : Nat := 0x%x\n" % (k, k, F))
    f.write("\n/-- The refuted sets. -/\ndef known : List Nat := [%s]\n" % ", ".join("F%d" % k for k in range(len(big))))
    f.write("\nend ClosedCycles\n")
parts = [[] for _ in range(FILES)]
for k in sorted(range(len(big)), key=lambda k: -len(big[k][1])):
    min(parts, key=lambda p: sum(len(big[x][1]) for x in p)).append(k)
for i, p in enumerate(parts):
    with open(ROOT + "/ClosedCycles/Part%d.lean" % (i + 1), "w") as f:
        f.write(HEAD.replace("ClosedCycles.Check", "ClosedCycles.Nodes"))
        for k in sorted(p):
            f.write("\ntheorem dead%d : go (known.take %d) 14 F%d %s ≠ 0 := by decide +kernel\n" % (k, k, k, num(big[k][1])))
        f.write("\nend ClosedCycles\n")
with open(ROOT + "/ClosedCycles/All.lean", "w") as f:
    f.write(HEAD.replace("public import ClosedCycles.Check", "\n".join(["public import ClosedCycles.Start"] + ["public import ClosedCycles.Part%d" % (i + 1) for i in range(FILES)])))
    f.write("\ntheorem top_ok : go (known.take %d) 14 start %s ≠ 0 := by decide +kernel\n" % (len(big), num(top)))
    f.write("\ntheorem top_dead {G : Type*} [AddCommGroup G] {x : Fin 14 → G} (h : Closed x) : False := by\n  have k0 : Known x (known.take 0) := Known.nil x\n")
    for k in range(len(big)):
        f.write("  have k%d : Known x (known.take %d) := k%d.snoc rfl (go_sound h k%d dead%d)\n" % (k + 1, k + 1, k, k, k))
    f.write("  exact go_sound h (K := known.take %d) k%d top_ok h.start_ok\n" % (len(big), len(big)))
    f.write("\nend ClosedCycles\n")
with open(ROOT + "/ClosedCycles/Tables.lean", "w") as f:
    f.write("module\n\npublic import Mathlib.Init\n\n/-! Constants of the search, written by `tools/generate.py` -/\n\n@[expose] public section\n\nnamespace ClosedCycles\n")
    f.write("\n/-- All vectors `v < 2 ^ 14` whose bit `b` is 0. -/\ndef mask : Nat → Nat\n" + "".join("  | %d => 0x%x\n" % (b, M[b]) for b in range(N)) + "  | _ => 0\n")
    f.write("\n/-- All vectors that belong to answers of question `c`. -/\ndef answers : Nat → Nat\n" + "".join("  | %d => 0x%x\n" % (c, Q[c]) for c in range(2 * N)) + "  | _ => 1\n")
    f.write("\n/-- The vectors that are known at the start. -/\ndef start : Nat := 0x%x\n" % F0)
    f.write("\nend ClosedCycles\n")
