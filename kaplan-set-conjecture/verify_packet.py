"""Check the file hashes and run every verification program of this packet. Python 3.9+ and a C++ compiler (g++)."""
import hashlib, os, shutil, subprocess, sys, tempfile, time
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); bad = 0
for line in open("SHA256SUMS"):
    h, name = line.split(None, 1); name = name.strip()
    if hashlib.sha256(open(name, "rb").read()).hexdigest() != h: bad += 1; print("HASH MISMATCH", name)
print("file hashes:", "ok" if not bad else f"{bad} mismatches", flush=True)
def step(title, cmd, want, save=None):
    global bad
    t = time.time(); r = subprocess.run(cmd, capture_output=True, text=True); good = r.returncode == 0 and want in r.stdout
    if save: open(save, "w").write(r.stdout)
    bad += not good; print(f"{'ok  ' if good else 'FAIL'} {title} ({time.time() - t:.0f} s)", flush=True)
    if not good: print(r.stdout[-1500:], r.stderr[-1500:])
if not shutil.which("g++"): print("PACKET FAILED: g++ is needed"); sys.exit(1)
tmp = tempfile.mkdtemp(); py = [sys.executable, "-B"]; f3 = os.path.join(tmp, "f3.txt"); threads = str(min(4, os.cpu_count() or 1))
for name in ("all_subsets", "deck"): subprocess.run(["g++", "-O3", "-std=c++17", "-o", os.path.join(tmp, name), f"check/{name}.cpp", "-pthread"], check=True)
step("dimension 3: all 2^27 subsets", [os.path.join(tmp, "all_subsets")], "27 117", f3)
step("Lemmas 3, 5, 6 with exact values for h = 3, 9, 27", py + ["check/lemmas.py", f3], "LEMMAS PASSED")
step("the deck of 81 cards: explicit sets, 28 to 47 and 61 to 81 cards", py + ["check/deck.py", f3], "TABLE PASSED")
step("48 to 60 cards: complete search", [os.path.join(tmp, "deck"), threads], "DECK CHECK PASSED")
shutil.rmtree(tmp)
log = open("lean/SetMaximum.log").read()
good = all(f"'SetMaximum.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log for n in ("kaplan_span", "maximum_eq"))
bad += not good; print("ok  " if good else "FAIL", "stored Lean log: both theorems, standard axioms (this program does not compile Lean, see README)")
kernel = open("lean/SetMaximum.nanoda.log").read(); good = "declarations with no errors" in kernel and "SetMaximum.kaplan_span" in kernel
bad += not good; print("ok  " if good else "FAIL", "stored log of the independent kernel nanoda: no errors")
print("PACKET", "FAILED" if bad else "VERIFIED"); sys.exit(bad > 0)
