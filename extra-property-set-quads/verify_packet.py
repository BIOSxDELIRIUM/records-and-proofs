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
if not shutil.which("g++"): print("PACKET FAILED: g++ is needed"); sys.exit(1)
tmp = tempfile.mkdtemp(); py = [sys.executable, "-B"]; f3 = os.path.join(tmp, "f3.txt"); exe = os.path.join(tmp, "spanning")
subprocess.run(["g++", "-O3", "-std=c++17", "-o", exe, "check/spanning.cpp"], check=True)
step("SET, 4 to 9 points: all 2^27 subsets of the space with 27 points", [exe, f3], "SPANNING SETS PASSED")
step("SET, finite part of the proof and test of the inequalities", py + ["check/constants.py", f3], "CONSTANTS PASSED")
step("EvenQuads: all subsets of the space with 16 points, best sets, published table", py + ["check/quads.py"], "QUADS PASSED")
shutil.rmtree(tmp)
for name, theorems in (("Quads", ("EvenQuads.conjecture6", "EvenQuads.maximum_eq", "EvenQuads.recursion", "EvenQuads.best_unique")), ("SharpLoss", ("SetMaximum.sharp_loss",))):
    log = open(f"lean/{name}.log").read(); kernel = open(f"lean/{name}.nanoda.log").read()
    good = all(f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log and t in kernel for t in theorems) and "declarations with no errors" in kernel and "sorry" not in log
    bad += not good; print("ok  " if good else "FAIL", f"stored logs of Lean and of the kernel nanoda for lean/{name}.lean (this program does not compile Lean, see README)")
print("PACKET", "FAILED" if bad else "VERIFIED"); sys.exit(bad > 0)
