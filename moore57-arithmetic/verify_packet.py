"""Check the file hashes and run every verification program of this packet. Python 3.9+ and g++."""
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
py = sys.executable
step("Theorem 2: explicit lattice", [py, "check/lattice18.py"], "LATTICE CHECK PASSED")
step("Theorem 4: five explicit extensions", [py, "check/extension_examples.py"], "EXTENSION EXAMPLES PASSED")
step("Theorem 5: partial graph, with the group", [py, "check/partial_graph.py"], "PARTIAL GRAPH CHECK PASSED")
step("Theorem 5: remaining part, all t", [py, "check/whole_graph_conditions.py", "--all"], "WHOLE GRAPH CHECK PASSED")
step("Theorem 5: local condition for the complement", [py, "check/complement.py"], "COMPLEMENT CHECK PASSED")
step("Theorem 5: no 24th branch, first program", [py, "check/maximal.py"], "MAXIMALITY CHECK PASSED")
tmp = tempfile.mkdtemp(); exe = os.path.join(tmp, "second")
if shutil.which("g++") and subprocess.run(["g++", "-O3", "-std=c++17", "-o", exe, "check/second.cpp"]).returncode == 0:
    for t, want in ((23, "0"), (22, "0"), (21, "112"), (20, "0")):
        step(f"Theorem 5: second program, {t} branches, {want} possible new leaves", [exe, f"data/partial{t}_matchings.txt", want], "SECOND CHECK PASSED")
    exe2 = os.path.join(tmp, "fractional57"); subprocess.run(["g++", "-O3", "-std=c++17", "-o", exe2, "check/fractional57.cpp"])
    step("Theorem 6 (b): certificate for 17 branches", [exe2, "data/partial23_matchings.txt", "data/partial17_weights.txt"], "CERTIFICATE VALID")
else: bad += 1; print("FAIL g++ is needed for the second program")
shutil.rmtree(tmp)
step("Theorem 6 (a): all 203 systems of degree 7", [py, "check/fractional7.py"], "DEGREE 7 CHECK PASSED")
step("Theorem 6 (a): second program", [py, "check/fractional7_second.py"], "DEGREE 7 SECOND CHECK PASSED")
step("Proposition 7 on the Hoffman-Singleton graph", [py, "check/duality_hs.py"], "DUALITY CHECK PASSED")
step("Proposition 9: Latin squares", [py, "check/latin_parity.py"], "violations: 0")
step("Proposition 9: two Moore graphs", [py, "check/sign_identity.py"], "SIGN IDENTITY CHECK PASSED")
log = open("lean/MooreLattice.log").read()
good = all(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log for n in ("moore_lattice_exists", "Piece.posdef", "standard_lattice_gives_graph")) and "error" not in log and "sorry" not in log
bad += not good; print("ok  " if good else "FAIL", "stored Lean log: three theorems, standard axioms (this program does not compile Lean; see README)")
print("PACKET", "FAILED" if bad else "VERIFIED"); sys.exit(bad > 0)
