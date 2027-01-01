# Independent Specification-Fidelity Audit of `anthropics/formal-math/lattices` (FIPS 203/204 + Lean 4.36.0)

Independent line-by-line audit of [`anthropics/formal-math/lattices`](https://github.com/anthropics/formal-math/tree/main/lattices) (commit `6bb031d7`, Lean `v4.34.1`), paired with a standalone zero-Mathlib Lean `4.36.0` formalization (`lattices_fips_audit_lean436/`) replayed through `leanchecker`, `leanchecker-paranoid`, and the independent Rust kernel `nanoda_bin`.

This package is a technical specification-fidelity audit; it does not claim any defect in NIST FIPS 203/204 or any unsoundness in Lean's kernel, and it credits prior public audits and related work by CIRG Statement #1, R. Riedinger (`arXiv:2612.02416`), and Aleksey Komissarov (`ad3002`, `anthropics/formal-math#70`, `doi:10.5281/zenodo.24704226`).

## Contents

- [LATTICES_SPEC_AUDIT_20261230.md](LATTICES_SPEC_AUDIT_20261230.md) — Audit of `PaperDefs/P01/Cases.lean` (`negacyclic`, FIPS 203 `CBD_η`/`Compress_d`/`Decompress_1`, FIPS 204 `Power2Round` with frozen `d = 13`, growing `uBits`, bare K-PKE vs. FO-transformed ML-KEM, uncompressed `A`, and omitted NTT congruence).
- [LATTICES_DEEP_AUDIT_CRYPTO_P02_P04_20261230.md](LATTICES_DEEP_AUDIT_CRYPTO_P02_P04_20261230.md) — Line-by-line audit of `CryptoDefs/`, `Challenge/Machine.lean`, `PaperDefs/Common/Circuits.lean`, `PaperDefs/P02–P04`, and `Weyl/Dim.lean`.
- [LATTICES_QLSTATEMENT_AUDIT_20261230.md](LATTICES_QLSTATEMENT_AUDIT_20261230.md) — Audit of the non-Comparator-checked `proof/QLStatement/` stack (exhaustive-search caveats in `MLKEM.lean:14-15` and `MLDSA.lean:15-16`, exact rational noise-variance fingerprints `5620369/2` and `8430561/10`, exact FIPS 203 squared-error sums `3076` and `1281`, and localized Schur–Weyl slacks in `MaxSlope/Exist.lean` and `ToldDegree.lean`).
- [lattices_fips_audit_lean436/Solution.lean](lattices_fips_audit_lean436/Solution.lean) — Six zero-Mathlib Lean `4.36.0` headline theorems (zero `sorry`, zero `native_decide`, zero `set_option`, `warningAsError = true`, standard axioms only):
  1. `mldsa_power2round_exact_range`
  2. `mldsa_frozen_d13_noise_collapse`
  3. `mlkem_ubits_forced_growth`
  4. `mlkem_fips203_exact_rounding_moments`
  5. `schur_weyl_exponent_tightening`
  6. `negacyclic_ring_exact_laws`
- `neg_controls/` — Five poisoned negative-control Lean files (`neg_1`..`neg_5`), all rejected by Lean `4.36.0` / strict axiom audit.
- `verification/` — Fresh multi-kernel replay logs (`lean_compile.log`, `leanchecker.log`, `nanoda.log`, `VERIFICATION_RECEIPT.json`).

## Replay

```bash
cd lattices_fips_audit_lean436
lake build
```

For full multi-kernel replay (`leanexport`, `leanchecker --silent --from-export`, `leanchecker-paranoid --silent --from-export`, and `nanoda_bin`), see `verification/VERIFICATION_RECEIPT.json` and `comparator.json`.

## License

Code and Lean formalizations: MIT ([LICENSE-CODE](LICENSE-CODE)). Prose documentation: CC BY 4.0 ([LICENSE-TEXT](LICENSE-TEXT)).
