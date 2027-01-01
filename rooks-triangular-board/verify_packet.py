"""Check the file hashes and run both verification programs of this packet. Python 3.9+, standard library only."""
import hashlib, os, subprocess, sys, time
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); bad = 0
for line in open("SHA256SUMS"):
    h, name = line.split(None, 1); name = name.strip()
    if hashlib.sha256(open(name, "rb").read()).hexdigest() != h: bad += 1; print("HASH MISMATCH", name)
print("file hashes:", "ok" if not bad else f"{bad} mismatches", flush=True)
for title, script, want in (("sets of rooks for n <= 400, upper bound, complete search for n <= 8", "check/rooks.py", "ROOKS PASSED"), ("the lemmas and the final inequality for the lower bound in Theorem 2", "check/bound.py", "LOWER BOUND PASSED")):
    t = time.time(); r = subprocess.run([sys.executable, "-B", script], capture_output=True, text=True); good = r.returncode == 0 and want in r.stdout
    bad += not good; print(r.stdout[-2500:].rstrip()); print(f"{'ok  ' if good else 'FAIL'} {title} ({time.time() - t:.0f} s)", flush=True)
    if not good: print(r.stderr[-1500:])
print("PACKET", "FAILED" if bad else "VERIFIED"); sys.exit(bad > 0)
