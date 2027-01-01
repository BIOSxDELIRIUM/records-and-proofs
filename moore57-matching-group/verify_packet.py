"""Check the file hashes and run the verification programs of this packet. Python 3.9+ and a C++ compiler (g++).

python3 verify_packet.py          one branch in 400 of the large search (about a minute)
python3 verify_packet.py --full   the complete search with both programs (about one and a half hours of processor time)
"""
import hashlib, os, re, shutil, subprocess, sys, tempfile, time
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); bad = 0; full = "--full" in sys.argv
for line in open("SHA256SUMS"):
    h, name = line.split(None, 1); name = name.strip()
    if hashlib.sha256(open(name, "rb").read()).hexdigest() != h: bad += 1; print("HASH MISMATCH", name)
print("file hashes:", "ok" if not bad else f"{bad} mismatches", flush=True)
def step(title, cmd, want):
    global bad
    t = time.time(); r = subprocess.run(cmd, capture_output=True, text=True); good = r.returncode == 0 and want in r.stdout
    bad += not good; print(f"{'ok  ' if good else 'FAIL'} {title} ({time.time() - t:.0f} s)", flush=True)
    if not good: print(r.stdout[-1500:], r.stderr[-1500:])
def note(good, title):
    global bad
    bad += not good; print("ok  " if good else "FAIL", title)
if not shutil.which("g++"): print("PACKET FAILED: g++ is needed"); sys.exit(1)
tmp = tempfile.mkdtemp(); py = [sys.executable, "-B"]; gens = os.path.join(tmp, "generators.txt"); search = os.path.join(tmp, "search"); threads = str(os.cpu_count() or 1)
step("the groups between PSL(3,4) and its normaliser", py + ["check/hyperovals.py", gens], "HYPEROVAL GROUPS PASSED")
note(open(gens).read() == open("data/generators.txt").read(), "generators are those used for the stored logs")
step("Petersen and Hoffman-Singleton graphs", py + ["check/known_graphs.py"], "KNOWN GRAPHS PASSED")
step("arithmetic of Proposition 3 and Theorems 6 and 7", py + ["check/fewer_branches.py"], "ARITHMETIC PASSED")
subprocess.run(["g++", "-O3", "-std=c++17", "-o", search, "check/sharply_transitive.cpp", "-pthread"], check=True)
step("control: a sharply transitive set in AGL(1,8) x AGL(1,7) is found", [search, "data/control_agl8_agl7.txt", threads, "1", "7:2"], "SHARPLY TRANSITIVE SET FOUND")
step("control: a sharply transitive set in PGL(2,7) x AGL(1,7) is found", [search, "data/control_pgl7_agl7.txt", threads, "1", "42:4"], "SHARPLY TRANSITIVE SET FOUND")
if full: step("Theorem 4: complete search", [search, gens, threads, "1", "2520:4", "5760:7"], "NO SHARPLY TRANSITIVE SET HAS A QUOTIENT IN THESE CLASSES")
else: step("Theorem 4: one branch in 400 (use --full for the complete search)", [search, gens, threads, "400", "2520:4", "5760:7"], "SAMPLE FINISHED, NOTHING FOUND")
# a second program, written without access to the first
second = os.path.join(tmp, "second"); shutil.copytree("check/second", second); top = os.getcwd(); os.chdir(second)
step("second program: its own construction of the groups", py + ["build.py"], "")
subprocess.run(["g++", "-O3", "-std=c++17", "-o", "search", "search.cpp"], check=True); group = "N" if full else "half"
title = "second program: complete search" if full else "second program: complete search in the extension by duality times field automorphism"
step(title + ", quotient of order 4", ["./search", group, "56", "56", "3", "0", "-1"], "EXHAUSTED class 3 size 56")
step(title + ", quotient of order 7", ["./search", group, "56", "56", "4", "0", "-1", "3"], "EXHAUSTED class 4 size 56")
os.chdir(top); shutil.rmtree(tmp)
for k, order in ((1, ["2520:4", "5760:7"]), (2, ["5760:7", "2520:4"])):
    log = open(f"data/search_order_{k}.log").read(); rows = re.findall(r"class (\S+): .*?, (\d+) second branches, (\d+) nodes, sets found (\d+)", log)
    note([r[0] for r in rows] == order and all(r[3] == "0" for r in rows) and "NO SHARPLY TRANSITIVE SET HAS A QUOTIENT IN THESE CLASSES" in log, f"stored log of the complete search, order {k}: {' + '.join(r[2] for r in rows)} nodes, nothing found")
log = open("lean/Primitive.log").read()
note(all(f"'LocalMatching.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log for n in ("dimension_57", "primitive", "primitive_57")), "stored Lean log: standard axioms (this program does not compile Lean, see README)")
kernel = open("lean/Primitive.nanoda.log").read(); note("declarations with no errors" in kernel and "LocalMatching.primitive" in kernel, "stored log of the independent kernel nanoda: no errors")
print("PACKET", "FAILED" if bad else "VERIFIED"); sys.exit(bad > 0)
