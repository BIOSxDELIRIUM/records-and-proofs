# Fourfold Sums of Punctured Cyclic Planar Difference Sets

**Author:** BIOS × Delirium Research Lab  
**Date:** 31 December 2026  
**Status:** Unrefereed working preprint and formal Lean 4 verification archive (no external peer review).

## Summary

Let $k \ge 5$ be an integer, let $v = k^2 + k + 1$, and let $D \subset \mathbb{Z}/v\mathbb{Z}$ be a cyclic planar difference set of order $k$ (meaning $|D| = k+1$ and every nonzero residue in $\mathbb{Z}/v\mathbb{Z}$ has a unique ordered representation $d - d'$ with $d, d' \in D$). We prove unconditionally—without assuming that $k$ is a prime power or that the associated cyclic projective plane is Desarguesian—that for every $p \in D$,

$$4(D \setminus \{p\}) = \mathbb{Z}/v\mathbb{Z},$$

where repetitions among the four summands are permitted. The threshold $k \ge 5$ is sharp: for $k \in \{2, 3, 4\}$, every cyclic planar difference set admits a puncture $p \in D$ with $4(D \setminus \{p\}) \ne \mathbb{Z}/v\mathbb{Z}$.

## Bibliographic Note on Krasikov–Schönheim (1990) and Lindström (2002)

We have **not** directly inspected the full print text of I. Krasikov and J. Schönheim, *A problem on complete difference sets*, *Congr. Numer.* 76 (1990), 35–42. Our bibliographic references rest strictly on two directly verified primary records:

1. **B. Lindström (2002)**, *Note on a problem of Krasikov and Schönheim for planar cyclic difference sets*, *European J. Combin.* 23 (2002), no. 1, 43–44 (DOI: `10.1006/eujc.2000.0463`, `Zbl 0997.05016`), verified via CrossRef and zbMATH Open, which cites Krasikov–Schönheim (1990) and proves that $0 \in 3(D - d)^*$ for every cyclic planar difference set $D$ and $d \in D$.
2. **zbMATH Open entry `Zbl 0862.05013`** (`https://zbmath.org/0862.05013`), which indexes the author summary of Krasikov–Schönheim (1990), stating that at least $k^2 - 2$ residues belong to $3D^*$, conjecturing $0 \in 3D^*$ and $3D^* = \mathbb{Z}/v\mathbb{Z}$ for sufficiently large $k$ (suggesting $k > 8$), noting that the authors could not decide whether $4D^* = \mathbb{Z}/v\mathbb{Z}$, and reporting $5D^* = \mathbb{Z}/v\mathbb{Z}$ for $k > 2$.

Accordingly, all remarks about fourfold and fivefold sums in Krasikov–Schönheim (1990) are attributed specifically to `Zbl 0862.05013` rather than to direct reading of the 1990 proceedings article. No claim of exhaustive historical-priority verification is made.

## Package Contents

| File | Description | License |
|---|---|---|
| `fourfold_planar_difference_sets.pdf` | Self-contained mathematical preprint (9 pages, compiled with Tectonic) | CC BY 4.0 |
| `fourfold_planar_difference_sets.tex` | LaTeX (`amsart`) source of the preprint | CC BY 4.0 |
| `FourfoldCompleteKernel.lean` | Self-contained Lean 4 proof (`import Lean` only; 12,483 lines, 563,808 bytes) | MIT |
| `verification/verify_lean.py` | Deterministic replay script (Lean compile, axiom audit, `leanexport`, `leanchecker`, `leanchecker-paranoid`, `nanoda_bin`, finite controls) | MIT |
| `verification/nanoda.json` | Configuration for independent Rust kernel check (`nanoda_bin`) | MIT |
| `verification/lean_compile.log` | Sanitized compilation and axiom-report log (830 reports, 0 errors, 0 `sorryAx`) | CC BY 4.0 |
| `verification/leanchecker.log` | Sanitized `leanchecker` and `leanchecker-paranoid` replay receipt | CC BY 4.0 |
| `verification/nanoda.log` | Sanitized `nanoda_bin` replay log (7,082 declarations checked, 0 errors) | CC BY 4.0 |
| `verification/VERIFICATION_RECEIPT.json` | Machine-readable hashes, versions, and finite-control check outputs | CC BY 4.0 |
| `CITATION.cff` | Citation metadata (CFF 1.2.0) | CC BY 4.0 |
| `LICENSE-TEXT` / `LICENSE-CODE` | Dual license texts (CC BY 4.0 for text/PDF; MIT for code/Lean) | — |
| `KS90_VERIFIED.md` | Verbatim zbMATH Open (`Zbl 0862.05013` / `Zbl 0997.05016`) bibliographic verification record | CC BY 4.0 |
| `PROVENANCE.md` | System provenance, verification checks, and primary artifact SHA-256 checksums | CC BY 4.0 |

## How to Reproduce

### 1. Verify the finite sharpness controls (Python 3.10+, < 1 second)

```bash
python3 verification/verify_lean.py --controls-only
```

This checks all explicit sharpness counterexamples ($k = 2, 3, 4$), the $k = 5$ exhaustive enumeration of all 10 non-zero $5$-orbits and 10 valid centered orbit pairs in $\mathbb{Z}/31\mathbb{Z}$, and the $k = 7$ control in $\mathbb{Z}/57\mathbb{Z}$.

### 2. Full Lean 4 + independent kernel replay (`leanchecker`, `leanchecker-paranoid`, `nanoda_bin`)

Verified on both **Lean 4.37.1** (primary) and **Lean 4.36.0** (`lean`, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` in the same toolchain `bin/` directory; no Mathlib installation or network access is needed):

```bash
python3 verification/verify_lean.py --version 4.37.1
# or under Lean 4.36.0:
python3 verification/verify_lean.py --version 4.36.0
```

Or specify an explicit toolchain binary directory:

```bash
python3 verification/verify_lean.py --bin /path/to/lean-4.37.1/bin
```

To run the core steps manually from a temporary working directory containing `FourfoldCompleteKernel.lean` and `verification/nanoda.json`:

```bash
lean -M2048 -j1 -o FourfoldCompleteKernel.olean FourfoldCompleteKernel.lean
LEAN_PATH="$PWD" LEAN_NUM_THREADS=1 leanexport FourfoldCompleteKernel \
  -- FourfoldFinal.fourfoldPuncturedPerfectDifferenceSet > fourfold.ndjson
LEAN_NUM_THREADS=1 leanchecker --silent --from-export fourfold.ndjson
LEAN_NUM_THREADS=1 leanchecker-paranoid --silent --from-export fourfold.ndjson
nanoda_bin nanoda.json
```

Expected verification properties:
- **Zero banned primitives:** 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `opaque`, 0 `unsafe`, 0 `extern`, 0 `implemented_by`, 0 `native_decide`, 0 `ofReduceBool`, 0 `bv_decide`.
- **Standard axioms only:** All 830 `#print axioms` reports use only subsets of `{propext, Classical.choice, Quot.sound}` (14 axiom-free, 816 standard-only); `FourfoldFinal.fourfoldPuncturedPerfectDifferenceSet` depends on `[propext, Classical.choice, Quot.sound]`.
- **Independent Rust kernel (`nanoda_bin`):** `Checked 7082 declarations with no errors` (Lean 4.37.1) and `Checked 6542 declarations with no errors` (Lean 4.36.0), with `unpermitted_axiom_hard_error: true`.

### 3. Recompile the PDF from LaTeX source

```bash
tectonic -X compile --untrusted fourfold_planar_difference_sets.tex
```

### 4. Verify SHA-256 checksums

Primary artifact byte counts and SHA-256 digests are recorded in `PROVENANCE.md` and `verification/VERIFICATION_RECEIPT.json`.

## Role of AI Tools

AI systems run by BIOS × Delirium Research Lab (Anthropic Claude, OpenAI Codex, and Google Gemini models) assisted with proof exploration, algebraic simplification, Lean 4 formalization, internal adversarial auditing, and manuscript preparation. The formal theorem has been checked mechanically by Lean 4.37.1, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin`; the manuscript has not undergone external mathematical peer review.

## Licenses

- **Manuscript, PDF, logs, and documentation:** Creative Commons Attribution 4.0 International (**CC BY 4.0**), see `LICENSE-TEXT`.
- **Lean 4 formalization (`FourfoldCompleteKernel.lean`) and Python verification script (`verification/verify_lean.py`):** **MIT License**, see `LICENSE-CODE`.
