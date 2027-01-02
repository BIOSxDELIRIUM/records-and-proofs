"""Check the file hashes and run the programs of this packet. Python 3.9+, standard library only."""
import hashlib, os, subprocess, sys, time
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); bad = 0
for line in open("SHA256SUMS"):
    h, name = line.split(None, 1); name = name.strip()
    if hashlib.sha256(open(name, "rb").read()).hexdigest() != h: bad += 1; print("HASH MISMATCH", name)
print("file hashes:", "ok" if not bad else f"{bad} mismatches", flush=True)
for what, cmd, mark in [("independent checker, all certificates", ["check/check_certs.py", "data/certificates.jsonl"], "OK: 433, failed: 0"),
                        ("our checker, all certificates", ["check/verify_certs.py", "data/certificates.jsonl"], "certificates verified: 433"),
                        ("decide 34 arrays again from scratch", ["check/decide_sample.py"], "differences: 0")]:
    t = time.time(); r = subprocess.run([sys.executable, "-B", *cmd], capture_output=True, text=True); good = r.returncode == 0 and mark in r.stdout
    bad += not good; print(f"{'ok  ' if good else 'FAIL'} {what} ({time.time() - t:.0f} s)", flush=True)
    if not good: print(r.stdout[-1500:] + r.stderr[-1500:])
print("PACKET", "FAILED" if bad else "VERIFIED"); sys.exit(bad > 0)
