"""Replay the proof from local sources using the Lean 4.36.0 toolchain.

The optional Nanoda checks read the completed export after Lean has exited.
Compilation and replay are serial. Temporary files are discarded by default.
"""

import argparse
import json
import os
import re
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
os.chdir(root)
receipts = Path("receipts")
receipts.mkdir(exist_ok=True)
os.environ["LEAN_NUM_THREADS"] = "1"
os.environ["RAYON_NUM_THREADS"] = "1"
version = subprocess.check_output(["lean", "--version"], text=True)
if "version 4.36.0" not in version:
    raise SystemExit("The toolchain pin requires Lean 4.36.0")
pin = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
(receipts / "version.txt").write_text(version)
main = [
    "BiRamsey.Ordinary.square_plus_one",
    "BiRamsey.squarePlusCounts",
    "BiRamsey.Ordinary.exact30",
    "BiRamsey.Ordinary.exact35",
    "BiRamsey.exactScalarWindow",
    "BiRamsey.Completion.existence",
    "BiRamsey.Ordinary.circulantBound",
]


def invoke(tool, args, output, stdin=None, reject=False):
    cmd = [str(pin / "bin" / tool)] + list(map(str, args))
    with output.open("w") as w:
        code = subprocess.run(
            cmd, stdout=w, stderr=subprocess.STDOUT, stdin=stdin
        ).returncode
    if (code and not reject) or (not code and reject):
        print(output.read_text()[:1800], file=sys.stderr)
        raise SystemExit(code or 1)


def compact_exporter(tmp):
    """Generate a temporary exporter from the pinned public Lean sources.
    The writer, its dependency traversal, and all checker settings are unchanged.
    Only imports, initial hash-map capacities and the executable entry point differ.
    """
    paths = pin / "src" / "lean"
    writer = (paths / "LeanExport" / "Basic.lean").read_text()
    driver = (paths / "LeanExport.lean").read_text()
    if (
        sha256(writer.encode()).hexdigest()
        != "2e839d4ac1ef1992cfe09c489a97928ad8f8eaea3925bc76b511c6bf85e1b8aa"
    ):
        raise ValueError("Unexpected LeanExport.Basic version")
    if (
        sha256(driver.encode()).hexdigest()
        != "ec95c53d108c5b014e7a53d6b88a4dbe41dc75c2e55102b2f8211268fcb94cf5"
    ):
        raise ValueError("Unexpected LeanExport driver version")
    writer = writer.replace(
        "public import Lean\n",
        "public import Init.Data.String\npublic import Lean.Environment\n"
        "public import Lean.Data.Json.Basic\npublic import Lean.Data.Json.Printer\n",
    )
    for number in (10000000, 200000, 100000):
        writer = writer.replace(
            "HashMap.emptyWithCapacity " + str(number), "HashMap.emptyWithCapacity 4096"
        )
    entry = driver.split("import LeanExport.Parse")[1].replace(
        "def main", "public def main"
    )
    body = writer + entry
    key = sha256(body.encode()).hexdigest()
    if key != "035adf2b1d88f3bea710b354f109f4fc2bb00b42942c4e174398d05a0158580f":
        raise ValueError("Unexpected compact exporter source")
    (tmp / "Mini.lean").write_text(body)
    invoke(
        "lean",
        ["-j1", "-M495", "-R", tmp, "-c", tmp / "Mini.c", tmp / "Mini.lean"],
        tmp / "mk.log",
    )
    invoke(
        "leanc",
        [
            "-leanshared",
            "-O0",
            "-Wl,--threads=1",
            "-Wl,-rpath," + str(pin / "lib" / "lean"),
            "-o",
            tmp / "mini",
            tmp / "Mini.c",
        ],
        tmp / "link.log",
    )
    print("Compact LeanExport source SHA256", key, flush=True)
    return str(tmp / "mini")


def replay(tmp, mode, cache, stock=False):
    tmp = tmp.resolve()
    os.environ["LEAN_PATH"] = str(tmp) + os.pathsep + str(pin / "lib" / "lean")
    modules = Path("modules.txt").read_text().splitlines()
    allnames, leanlog, checkerlog = [], [], []
    chain = sha256(version.encode())
    if len(modules) != 46 or len(set(modules)) != 46:
        raise ValueError("Unexpected module inventory")
    if set(modules) != {p.stem for p in root.glob("*.lean")}:
        raise ValueError("The source inventory does not match modules.txt")
    for m in modules:
        if not re.fullmatch("[A-Za-z][A-Za-z0-9]*", m):
            raise ValueError(m)
        source = Path(m + ".lean")
        data = source.read_bytes()
        names = re.findall(r"^#print axioms (\S+)", data.decode(), re.M)
        allnames.extend(names)
        chain.update(sha256(data).digest())
        obj, lg, ck, st = (
            tmp / (m + "." + ext) for ext in ("olean", "log", "check", "stamp")
        )
        key = chain.hexdigest()
        reuse = (
            cache
            and all(f.is_file() for f in (obj, lg, ck, st))
            and st.read_text() == key
        )
        if not reuse:
            invoke(
                "lean",
                ["-j1", "-M540", "-DwarningAsError=true", "-R", ".", "-o", obj, source],
                lg,
            )
            invoke("leanchecker", [m], ck)
            st.write_text(key)
        print("Reused" if reuse else "Lean and leanchecker accepted", m, flush=True)
        leanlog.append(lg.read_text())
        checkerlog.append(ck.read_text())
    log = "".join(leanlog)
    (receipts / "lean.log").write_text(log)
    (receipts / "leanchecker.log").write_text("".join(checkerlog))
    if len(allnames) != 455 or len(set(allnames)) != 455:
        raise ValueError("Theorem list mismatch")
    actual = []
    for line in log.splitlines():
        match = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",
            line,
        )
        if match is None:
            raise ValueError(line)
        actual.append(match[1])
        if match[2] and set(match[2].split(", ")) - {
            "Classical.choice",
            "Quot.sound",
            "propext",
        }:
            raise ValueError("Unexpected axiom in " + line)
        if match[1] in main:
            print(line)
    if actual != allnames or not set(main) <= set(actual):
        raise ValueError("Unexpected #print axioms output")
    for kind in ("Positive", "Negative"):
        file = tmp / (kind + ".lean")
        file.write_text(Path(kind + ".txt").read_text())
        out = receipts / (kind.lower() + ".log")
        invoke(
            "lean",
            ["-j1", "-M540", "-DwarningAsError=true", file],
            out,
            reject=(kind == "Negative"),
        )
        text = out.read_text().replace(str(tmp) + "/", "")
        out.write_text(text)
        count = file.read_text().count("example :")
        if kind == "Negative" and (
            text.count("error:") != count or text.count("is false") != count
        ):
            raise ValueError(
                "Every negative control must fail because the statement is false"
            )
        print(kind, count, flush=True)
    if mode:
        nms = allnames if mode == "all" else main
        path = tmp / "export.ndjson"
        exporter = "leanexport" if stock else compact_exporter(tmp)
        os.environ["LEAN_SYSROOT"] = str(pin)
        os.environ["PATH"] = str(pin / "bin") + os.pathsep + os.environ["PATH"]
        invoke(exporter, ["Critical", "--", *nms], path)
        digest = sha256()
        with path.open("rb") as raw:
            for block in iter(lambda: raw.read(1048576), b""):
                digest.update(block)
        print("Export SHA256", digest.hexdigest(), flush=True)

        config = {
            "num_threads": 1,
            "use_stdin": True,
            "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "print_success_message": True,
        }
        conf = tmp / "nanoda.json"
        conf.write_text(json.dumps(config))
        out = receipts / ("nanoda-" + mode + ".log")
        with path.open("rb") as f:
            invoke("nanoda_bin", [conf], out, stdin=f)
        text = out.read_text()
        success = re.search(
            r"^Checked [1-9][0-9]* declarations with no errors$", text, re.M
        )
        if not success or "Unable to print" in text:
            raise ValueError("Nanoda did not report success")
        print(success[0])
        if mode == "all":
            replay_log = receipts / "from-export.log"
            invoke("leanchecker", ["--from-export", path], replay_log)
            line = replay_log.read_text().strip()
            if "Lean default kernel accepts the solution" not in line:
                raise ValueError("The default kernel did not accept the export")
            print(line)
    print("VERIFIED", len(allnames), "named theorems in", len(modules), "modules")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    a = p.add_mutually_exclusive_group()
    a.add_argument(
        "--nanoda",
        action="store_true",
        help="check the seven main statements and their dependencies",
    )
    a.add_argument(
        "--all", action="store_true", help="check every named theorem using Nanoda"
    )
    p.add_argument(
        "--stock-exporter",
        action="store_true",
        help="use the installed export executable, which may require more memory",
    )
    opt = p.parse_args()
    with TemporaryDirectory(prefix="K2-wide-") as name:
        replay(
            Path(name),
            "all" if opt.all else ("main" if opt.nanoda else None),
            False,
            opt.stock_exporter,
        )
