"""Check the file hashes and run the programs of this packet. Python 3.9+, standard library only.
If a C++ compiler (c++, g++ or clang++) is found, the finite part of the proof (check/gap.cpp) is compiled and run too."""
import hashlib, os, shutil, subprocess, sys, tempfile, time
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); bad = 0
for line in open("SHA256SUMS"):
    h, name = line.split(None, 1); name = name.strip()
    if hashlib.sha256(open(name, "rb").read()).hexdigest() != h: bad += 1; print("HASH MISMATCH", name)
print("file hashes:", "ok" if not bad else f"{bad} mismatches", flush=True)
def run(title, cmd, want):
    global bad
    t = time.time(); r = subprocess.run(cmd, capture_output=True, text=True); good = r.returncode == 0 and want in r.stdout
    bad += not good; print(f"{'ok  ' if good else 'FAIL'} {title} ({time.time() - t:.0f} s)", flush=True)
    if not good: print(r.stdout[-1500:], r.stderr[-1500:])
run("numbers, examples, lemmas and small groups", [sys.executable, "-B", "check/bound.py"], "BOUND PASSED")
cxx = next((c for c in ("c++", "g++", "clang++") if shutil.which(c)), None)
if cxx:
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "gap"); r = subprocess.run([cxx, "-std=c++17", "-O3", "-o", exe, "check/gap.cpp"], capture_output=True, text=True)
        if r.returncode: bad += 1; print("FAIL check/gap.cpp does not compile", r.stderr[-800:])
        else: run("the finite part of the proof, Section 9", [exe], "GAP PASSED")
else: print("skip the finite part of the proof, Section 9: no C++ compiler found", flush=True)
print("PACKET", "FAILED" if bad else "VERIFIED"); sys.exit(bad > 0)
