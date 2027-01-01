"""Check the file hashes and run every verification program of this packet. Python 3.9+ and a C++ compiler (g++)."""
import hashlib, os, shutil, subprocess, sys, tempfile, time
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); bad = 0
for line in open("SHA256SUMS"):
    h, name = line.split(None, 1); name = name.strip()
    if hashlib.sha256(open(name, "rb").read()).hexdigest() != h: bad += 1; print("HASH MISMATCH", name)
print("file hashes:", "ok" if not bad else f"{bad} mismatches", flush=True)
def step(title, cmd, want):
    global bad
    t = time.time(); r = subprocess.run(cmd, capture_output=True, text=True); good = r.returncode == 0 and want in r.stdout
    bad += not good; print(f"{'ok  ' if good else 'FAIL'} {title} ({time.time() - t:.0f} s)", flush=True)
    if not good: print(r.stdout[-1500:], r.stderr[-1500:])
py = [sys.executable, "-B"]; tmp = tempfile.mkdtemp(); made = os.path.join(tmp, "theorem6.txt")
step("Theorem 1, q = 29: 30 branches, eigenvalue -29", py + ["check/thirty_branches.py"], "THIRTY BRANCHES PASSED")
step("Theorem 3, q = 31: 31 branches with 55 leaves each", py + ["check/thirty_one_branches.py"], "THIRTY-ONE BRANCHES PASSED")
step("Theorem 4: the cyclic construction on 22 branches", py + ["check/cyclic22.py"], "CYCLIC CONSTRUCTION PASSED")
step("Table: the graph with 62873 edges extends a graph as in Theorem 6", py + ["check/augmented.py"], "AUGMENTED GRAPH PASSED")
step("Theorem 6: the graph from the plane of order 49", py + ["check/subplanes.py", made], "SUBPLANE CONSTRUCTION PASSED")
if shutil.which("g++"):
    for name in ("eigenvalues23", "girth"): subprocess.run(["g++", "-O3", "-std=c++17", "-o", os.path.join(tmp, name), f"check/{name}.cpp"], check=True)
    girth = os.path.join(tmp, "girth")
    step("Theorem 5: 23 branches, strict eigenvalue bounds, no 24th branch", [os.path.join(tmp, "eigenvalues23"), "data/partial23_matchings.txt", "0"], "SECOND CHECK PASSED")
    step("Theorem 6: girth 5, 59109 edges, whole tree", [girth, made, "59109", "tree"], "GIRTH CHECK PASSED")
    step("Table: girth 5, 62873 edges, whole tree", [girth, "data/graph3250_with_tree.txt", "62873", "tree"], "GIRTH CHECK PASSED")
    step("Table: girth 5, 74175 edges", [girth, "data/graph3250_dense.txt", "74175"], "GIRTH CHECK PASSED")
else: bad += 1; print("FAIL g++ is needed")
shutil.rmtree(tmp); log = open("lean/PotentialSubgraphs.log").read()
good = all(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log for n in ("conjecture_1_is_false", "conjecture_2_is_false", "exists_potential_56_31"))
bad += not good; print("ok  " if good else "FAIL", "stored Lean log: three theorems, standard axioms (this program does not compile Lean, see README)")
print("PACKET", "FAILED" if bad else "VERIFIED"); sys.exit(bad > 0)
