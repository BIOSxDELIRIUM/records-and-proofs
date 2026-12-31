#!/usr/bin/env python3
"""Deterministic local verification for FourfoldCompleteKernel.lean and finite controls.

Compiles FourfoldCompleteKernel.lean with Lean 4 (no Mathlib), checks for banned proof
primitives, audits all #print axioms reports against {propext, Classical.choice, Quot.sound},
exports FourfoldFinal.fourfoldPuncturedPerfectDifferenceSet via leanexport, replays the
exported proof through leanchecker, leanchecker-paranoid, and the independent Rust kernel
nanoda_bin, and checks the finite sharpness controls (k = 2, 3, 4, 5, 7).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List

HERE = Path(__file__).resolve().parent
PKG_ROOT = HERE.parent
SOURCE = PKG_ROOT / "FourfoldCompleteKernel.lean"
TARGET_DECL = "FourfoldFinal.fourfoldPuncturedPerfectDifferenceSet"
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BANNED_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bopaque\b",
    r"\bunsafe\b",
    r"\bextern\b",
    r"implemented_by",
    r"\bnative_decide\b",
    r"\bofReduceBool\b",
    r"\bbv_decide\b",
]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def find_toolchain_bin(explicit_bin: Path | None, version: str | None) -> Path:
    if explicit_bin is not None:
        return explicit_bin.expanduser().resolve()
    if version:
        cand = Path.home() / ".elan" / "toolchains" / f"leanprover--lean4---v{version}" / "bin"
        if (cand / "lean").is_file():
            return cand
    lean_exe = shutil.which("lean")
    if lean_exe:
        return Path(lean_exe).resolve().parent
    raise RuntimeError("Could not locate Lean toolchain bin directory; pass --bin or --version.")


def verify_finite_controls() -> Dict[str, Any]:
    """Independently check sharpness at k=2,3,4 and coverage at k=5 (exhaustive) and k=7."""
    def check_pds(D: List[int], k: int) -> Dict[str, Any]:
        v = k * k + k + 1
        assert len(set(D)) == k + 1
        diffs = {(a - b) % v for a in D for b in D if a != b}
        assert len(diffs) == v - 1 and 0 not in diffs
        failures = []
        for p in sorted(D):
            A = [x for x in D if x != p]
            s2 = {(a + b) % v for a in A for b in A}
            s4 = {(x + y) % v for x in s2 for y in s2}
            missing = sorted(set(range(v)) - s4)
            if missing:
                failures.append({"deleted": p, "missing_in_4A": missing})
        return {"k": k, "v": v, "D": D, "punctured_failures": failures}

    controls = [
        check_pds([0, 1, 3], 2),
        check_pds([0, 1, 3, 9], 3),
        check_pds([0, 1, 4, 14, 16], 4),
        check_pds([7, 9, 14, 15, 18], 4),
        check_pds([1, 5, 25, 11, 24, 27], 5),
        check_pds([1, 5, 25, 17, 22, 23], 5),
        check_pds([5, 17, 19, 30, 35, 38, 39, 45], 7),
    ]
    assert len(controls[0]["punctured_failures"]) == 3
    assert len(controls[1]["punctured_failures"]) == 4
    assert len(controls[2]["punctured_failures"]) == 2
    assert len(controls[3]["punctured_failures"]) == 2
    assert len(controls[4]["punctured_failures"]) == 0
    assert len(controls[5]["punctured_failures"]) == 0
    assert len(controls[6]["punctured_failures"]) == 0

    # Exhaustive check of all centered 5-invariant pairs of length-3 orbits in Z/31Z
    orbits = sorted({tuple(sorted({i, (5 * i) % 31, (25 * i) % 31})) for i in range(1, 31)})
    assert len(orbits) == 10
    valid_k5 = []
    for i in range(len(orbits)):
        for j in range(i + 1, len(orbits)):
            D = list(orbits[i]) + list(orbits[j])
            if len({(a - b) % 31 for a in D for b in D if a != b}) == 30:
                res = check_pds(D, 5)
                assert len(res["punctured_failures"]) == 0
                valid_k5.append([orbits[i][0], orbits[j][0]])
    assert len(valid_k5) == 10
    return {
        "controls": controls,
        "k5_non_zero_orbits": len(orbits),
        "k5_valid_centered_orbit_pairs": valid_k5,
        "all_controls_passed": True,
    }


def sanitize_output(text: str, work: Path, tools: Path) -> str:
    """Strip any temporary or host-specific directory prefixes from saved logs."""
    out = text.replace(str(work), ".").replace(str(tools), "<toolchain>/bin")
    home = str(Path.home())
    out = out.replace(home, "~")
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Path to Lean toolchain bin directory")
    parser.add_argument("--version", type=str, default="4.37.1", help="Elan Lean version (default: 4.37.1)")
    parser.add_argument("--save-logs", action="store_true", help="Write sanitized logs and receipt into verification/")
    parser.add_argument("--controls-only", action="store_true", help="Run only the finite numerical controls")
    args = parser.parse_args()

    finite_results = verify_finite_controls()
    if args.controls_only:
        print(json.dumps(finite_results, indent=2))
        return 0

    if not SOURCE.is_file():
        raise FileNotFoundError(f"Missing Lean source: {SOURCE}")

    src_bytes = SOURCE.read_bytes()
    src_text = src_bytes.decode("utf-8")
    src_sha = sha256_bytes(src_bytes)

    banned_hits: Dict[str, int] = {}
    for pat in BANNED_PATTERNS:
        hits = len(re.findall(pat, src_text))
        banned_hits[pat] = hits
        if hits != 0:
            raise RuntimeError(f"Banned proof primitive {pat!r} found ({hits} hits)")

    set_options = re.findall(r"^set_option .*$", src_text, re.M)
    tools = find_toolchain_bin(args.bin, args.version)
    required_tools = ["lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin"]
    for t in required_tools:
        if not (tools / t).is_file():
            raise FileNotFoundError(f"Required tool {t} not found in {tools}")

    with tempfile.TemporaryDirectory(prefix="fourfold_verify_") as td:
        work = Path(td)
        shutil.copyfile(SOURCE, work / "FourfoldCompleteKernel.lean")

        run_env = {
            "PATH": f"{tools}:{os.getenv('PATH', '/usr/bin:/bin')}",
            "HOME": os.getenv("HOME", ""),
            "LEAN_PATH": str(work),
            "LEAN_NUM_THREADS": "1",
        }

        def exec_tool(tool: str, cmd: List[str], timeout: int = 240, binary_out: bool = False) -> tuple[subprocess.CompletedProcess, float]:
            t0 = time.monotonic()
            proc = subprocess.run(
                [str(tools / tool), *cmd],
                cwd=work,
                env=run_env,
                capture_output=True,
                text=not binary_out,
                timeout=timeout,
            )
            return proc, round(time.monotonic() - t0, 2)

        ver_proc, _ = exec_tool("lean", ["--version"], timeout=30)
        if ver_proc.returncode != 0:
            raise RuntimeError(f"lean --version failed: {ver_proc.stderr}")
        lean_version = ver_proc.stdout.strip()

        comp_proc, comp_s = exec_tool(
            "lean",
            ["-M2048", "-j1", "-o", "FourfoldCompleteKernel.olean", "FourfoldCompleteKernel.lean"],
            timeout=300,
        )
        comp_log = sanitize_output(comp_proc.stdout + comp_proc.stderr, work, tools)
        if comp_proc.returncode != 0:
            print(comp_log[-2000:], file=sys.stderr)
            raise RuntimeError(f"lean compile failed with rc={comp_proc.returncode}")

        # Audit every #print axioms report in stdout
        expected_ax = len(re.findall(r"^#print axioms ", src_text, re.M))
        ax_reports = re.findall(
            r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
            comp_log,
            re.M,
        )
        if len(ax_reports) != expected_ax:
            raise RuntimeError(
                f"Expected {expected_ax} #print axioms reports, parsed {len(ax_reports)}"
            )
        axiom_free = 0
        standard_only = 0
        target_axioms: List[str] | None = None
        for decl, ax_str in ax_reports:
            axs = sorted(a.strip() for a in ax_str.split(",") if a.strip())
            extra = set(axs) - PERMITTED_AXIOMS
            if extra:
                raise RuntimeError(f"Unpermitted axioms in {decl}: {extra}")
            if not axs:
                axiom_free += 1
            else:
                standard_only += 1
            if decl == TARGET_DECL:
                target_axioms = axs
        if target_axioms is None:
            raise RuntimeError(f"Target theorem {TARGET_DECL} missing from #print axioms output")

        olean_sha = sha256_file(work / "FourfoldCompleteKernel.olean")

        exp_proc, exp_s = exec_tool(
            "leanexport",
            ["FourfoldCompleteKernel", "--", TARGET_DECL],
            timeout=180,
            binary_out=True,
        )
        if exp_proc.returncode != 0:
            raise RuntimeError(f"leanexport failed: {exp_proc.stderr.decode('utf-8', 'replace')[:500]}")
        ndjson_bytes = exp_proc.stdout
        ndjson_path = work / "fourfold.ndjson"
        ndjson_path.write_bytes(ndjson_bytes)
        ndjson_sha = sha256_bytes(ndjson_bytes)
        export_err = sanitize_output(exp_proc.stderr.decode("utf-8", "replace"), work, tools)

        chk_proc, chk_s = exec_tool("leanchecker", ["--silent", "--from-export", "fourfold.ndjson"], timeout=180)
        chk_log = sanitize_output(chk_proc.stdout + chk_proc.stderr, work, tools)
        if chk_proc.returncode != 0:
            raise RuntimeError(f"leanchecker failed: {chk_log[:500]}")

        pchk_proc, pchk_s = exec_tool("leanchecker-paranoid", ["--silent", "--from-export", "fourfold.ndjson"], timeout=180)
        pchk_log = sanitize_output(pchk_proc.stdout + pchk_proc.stderr, work, tools)
        if pchk_proc.returncode != 0:
            raise RuntimeError(f"leanchecker-paranoid failed: {pchk_log[:500]}")

        nanoda_cfg = {
            "export_file_path": "fourfold.ndjson",
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "num_threads": 1,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
            "pp_declars": [TARGET_DECL],
            "pp_to_stdout": True,
        }
        nanoda_cfg_text = json.dumps(nanoda_cfg, indent=2) + "\n"
        (work / "nanoda.json").write_text(nanoda_cfg_text, encoding="utf-8")

        nan_proc, nan_s = exec_tool("nanoda_bin", ["nanoda.json"], timeout=180)
        nan_log = sanitize_output(nan_proc.stdout + nan_proc.stderr, work, tools)
        if nan_proc.returncode != 0 or "Checked" not in nan_log or "with no errors" not in nan_log:
            raise RuntimeError(f"nanoda_bin failed: {nan_log[:500]}")

        decl_match = re.search(r"Checked (\d+) declarations with no errors", nan_log)
        nanoda_decls = int(decl_match.group(1)) if decl_match else None

        receipt: Dict[str, Any] = {
            "source_file": "FourfoldCompleteKernel.lean",
            "source_sha256": src_sha,
            "source_bytes": len(src_bytes),
            "source_lines": len(src_text.splitlines()),
            "target_declaration": TARGET_DECL,
            "lean_version": lean_version,
            "banned_primitives": banned_hits,
            "declared_set_options": set_options,
            "compile": {
                "exit_code": comp_proc.returncode,
                "elapsed_seconds": comp_s,
                "olean_sha256": olean_sha,
                "axiom_reports_total": len(ax_reports),
                "axiom_free_declarations": axiom_free,
                "standard_axiom_declarations": standard_only,
                "target_axioms": target_axioms,
            },
            "leanexport": {
                "exit_code": exp_proc.returncode,
                "elapsed_seconds": exp_s,
                "ndjson_bytes": len(ndjson_bytes),
                "ndjson_sha256": ndjson_sha,
                "stderr": export_err.strip(),
            },
            "leanchecker": {
                "exit_code": chk_proc.returncode,
                "elapsed_seconds": chk_s,
                "binary_sha256": sha256_file(tools / "leanchecker"),
                "status": "PASS",
            },
            "leanchecker_paranoid": {
                "exit_code": pchk_proc.returncode,
                "elapsed_seconds": pchk_s,
                "binary_sha256": sha256_file(tools / "leanchecker-paranoid"),
                "status": "PASS",
            },
            "nanoda_bin": {
                "exit_code": nan_proc.returncode,
                "elapsed_seconds": nan_s,
                "binary_sha256": sha256_file(tools / "nanoda_bin"),
                "declarations_checked": nanoda_decls,
                "status": "PASS",
            },
            "finite_controls": finite_results,
        }

        if args.save_logs:
            (HERE / "nanoda.json").write_text(nanoda_cfg_text, encoding="utf-8")
            (HERE / "lean_compile.log").write_text(
                f"# Lean version: {lean_version}\n"
                f"# Command: lean -M2048 -j1 -o FourfoldCompleteKernel.olean FourfoldCompleteKernel.lean\n"
                f"# Exit code: {comp_proc.returncode} ({comp_s}s)\n"
                f"# Source SHA-256: {src_sha}\n"
                f"# OLean SHA-256: {olean_sha}\n\n"
                + comp_log,
                encoding="utf-8",
            )
            (HERE / "leanchecker.log").write_text(
                f"# Lean version: {lean_version}\n"
                f"# Export NDJSON SHA-256: {ndjson_sha} ({len(ndjson_bytes)} bytes)\n"
                f"# Command 1: leanchecker --silent --from-export fourfold.ndjson\n"
                f"# Exit code: {chk_proc.returncode} ({chk_s}s)\n"
                f"{chk_log}"
                f"# Command 2: leanchecker-paranoid --silent --from-export fourfold.ndjson\n"
                f"# Exit code: {pchk_proc.returncode} ({pchk_s}s)\n"
                f"{pchk_log}",
                encoding="utf-8",
            )
            (HERE / "nanoda.log").write_text(
                f"# Independent Rust kernel replay via nanoda_bin\n"
                f"# Export NDJSON SHA-256: {ndjson_sha}\n"
                f"# Command: nanoda_bin nanoda.json\n"
                f"# Exit code: {nan_proc.returncode} ({nan_s}s)\n\n"
                + nan_log,
                encoding="utf-8",
            )
            (HERE / "VERIFICATION_RECEIPT.json").write_text(
                json.dumps(receipt, indent=2) + "\n", encoding="utf-8"
            )

        print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
