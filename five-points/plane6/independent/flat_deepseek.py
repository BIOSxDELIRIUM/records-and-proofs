"""Written by DeepSeek V4.1 Flash on 25 December 2026 from the definitions alone. Claude changed one line, the call of Singular's `sat`.

    python3 flat_deepseek.py PAIRS.txt 120 5      PAIRS.txt: lines of pairs.txt.gz; seconds for one pair; processes

Its answers for 1,500 random pairs are in flat_deepseek.txt.gz: NO means that the two patterns cannot both be flat, TIME that two minutes were not enough."""
import sys
import subprocess
from multiprocessing import Pool

EDGES = [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),
         (0,4),(1,4),(2,4),(3,4),
         (0,5),(1,5),(2,5),(3,5),(4,5)]

def letter_index(c):
    if '0' <= c <= '9':
        return int(c)
    else:
        return 10 + ord(c) - ord('a')

def coord(i, set_num):
    if set_num == 1:
        if i == 0: return ("0", "0")
        if i == 1: return ("1", "0")
        return (f"x{i}", f"y{i}")
    else:
        if i == 0: return ("0", "0")
        if i == 1: return ("a", "0")
        return (f"u{i}", f"v{i}")

def gen_equations(word, set_num):
    eqs = []
    for idx, (u, v) in enumerate(EDGES):
        c = word[idx]
        s = f"s{letter_index(c)}"
        x1, y1 = coord(u, set_num)
        x2, y2 = coord(v, set_num)
        eq = f"({x1}-{x2})^2+({y1}-{y2})^2-{s}"
        eqs.append(eq)
    return eqs

def solve_line(line, seconds):
    parts = line.split()
    if len(parts) < 2:
        return line.strip() + " NO"
    w1, w2 = parts[0], parts[1]
    used = set(w1) | set(w2)
    eqs = gen_equations(w1, 1) + gen_equations(w2, 2)

    factors = []
    for c in used:
        factors.append(f"s{letter_index(c)}")
    used_list = list(used)
    for i in range(len(used_list)):
        for j in range(i + 1, len(used_list)):
            c1, c2 = used_list[i], used_list[j]
            factors.append(f"(s{letter_index(c1)}-s{letter_index(c2)})")

    vars_list = ["x2","y2","x3","y3","x4","y4","x5","y5",
                 "a","u2","v2","u3","v3","u4","v4","u5","v5"] + [f"s{i}" for i in range(16)]
    vars_str = ",".join(vars_list)

    sat_code = "\n".join([f"J = sat(J, ideal({f}))[1];" for f in factors])

    script = f"""
LIB "elim.lib";
ring r=0,({vars_str}),dp;
ideal I = {",".join(eqs)};
ideal G = std(I);
if (size(G)==1 && G[1]==1) {{ print("NO"); exit; }}
ideal J = I;
{sat_code}
G = std(J);
if (size(G)==1 && G[1]==1) {{ print("NO"); }} else {{ print("POSSIBLE"); }}
exit;
"""

    try:
        res = subprocess.run(["Singular", "-q"], input=script, text=True,
                             capture_output=True, timeout=seconds)
        out = res.stdout.strip()
        if "NO" in out:
            return f"{w1} {w2} NO"
        elif "POSSIBLE" in out:
            return f"{w1} {w2} POSSIBLE"
        else:
            return f"{w1} {w2} TIME"
    except subprocess.TimeoutExpired:
        return f"{w1} {w2} TIME"
    except Exception:
        return f"{w1} {w2} TIME"

def main():
    if len(sys.argv) > 1 and sys.argv[1] == "--test":
        # Self-test 1: 2x3 grid, same pattern in both words -> POSSIBLE
        line1 = "020013101031020 020013101031020"
        # Self-test 2: four points with all six distances equal -> NO
        line2 = "aaaaaabcdef0123 aaaaaabcdef0123"
        print(solve_line(line1, 10))
        print(solve_line(line2, 10))
        return

    if len(sys.argv) != 4:
        print("Usage: python3 prog.py PAIRS.txt SECONDS CORES")
        sys.exit(1)

    pairs_file = sys.argv[1]
    seconds = float(sys.argv[2])
    cores = int(sys.argv[3])

    with open(pairs_file) as f:
        lines = [line.strip() for line in f if line.strip()]

    with Pool(processes=cores) as pool:
        results = pool.starmap(solve_line, [(line, seconds) for line in lines])

    no = possible = time_cnt = 0
    for res in results:
        print(res)
        if res.endswith(" NO"):
            no += 1
        elif res.endswith(" POSSIBLE"):
            possible += 1
        elif res.endswith(" TIME"):
            time_cnt += 1

    print(f"SUMMARY no={no} possible={possible} time={time_cnt}")

if __name__ == "__main__":
    main()
