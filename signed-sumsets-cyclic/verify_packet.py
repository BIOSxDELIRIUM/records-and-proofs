"""Check the file hashes and run the verification program of this packet. Python 3.9+, standard library only."""
import hashlib, os, subprocess, sys, time
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); bad = 0
for line in open("SHA256SUMS"):
    h, name = line.split(None, 1); name = name.strip()
    if hashlib.sha256(open(name, "rb").read()).hexdigest() != h: bad += 1; print("HASH MISMATCH", name)
print("file hashes:", "ok" if not bad else f"{bad} mismatches", flush=True)
t = time.time(); r = subprocess.run([sys.executable, "-B", "check/signed_sums.py"], capture_output=True, text=True); good = r.returncode == 0 and "SIGNED SUMS PASSED" in r.stdout
bad += not good; print(r.stdout[-2500:].rstrip()); print(f"{'ok  ' if good else 'FAIL'} complete enumerations against the theorem and the conjecture ({time.time() - t:.0f} s)")
if not good: print(r.stderr[-1500:])
print("PACKET", "FAILED" if bad else "VERIFIED"); sys.exit(bad > 0)
