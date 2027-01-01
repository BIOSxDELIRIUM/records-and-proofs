# Takemura Primitive-Root Circulant SNF (Track C): Integral Decomposition, mod-d Obstruction, $p \le 10^7$ Census, and 40-Theorem Lean 4.36.0 + nanoda Certification

## Explicit Attribution and Priority Boundary

This package addresses structural questions around Kenichi Takemura's primitive-root row-circulant matrix $T_p$ (`arXiv:2601.10757v1`, Section 7). Four prior works directly bound any novelty claim:

1. **Zixuan He (December 15, 2026)** (`doi:10.5281/zenodo.25258373`, surviving DataCite metadata): already publicly disclosed primitive-root independence, the torsion order $p^{(p-1)/2} h_p^-$, the classification $p \le 19$ vs. $p \ge 23$ via Masley–Montgomery, and the counterexample $\mathrm{SNF}(T_{23}) = \mathrm{diag}(1, 23^{10}, 69, 0^{10})$. **We make no priority claim for the $p = 23$ counterexample or the $h_p^- = 1$ classification.**
2. **René Schoof (1998)** (*Math. Comp.* 67, p. 1226), **R. Queme (2007)**, and **Tetsuya Taniguchi (2008)** (*J. Théor. Nombres Bordeaux* 20, Prop. 3.4): established the cyclotomic minus class-group cyclicity range $p \le 509$ and the rank obstruction at $(p, \ell) = (3299, 3)$.

## What This Package Contains

- **Manuscripts:**
  - [paper_takemura_snf_v3_draft.pdf](paper_takemura_snf_v3_draft.pdf) & [paper_takemura_snf_v3_draft.tex](paper_takemura_snf_v3_draft.tex) — v3 extended manuscript covering the exhaustive $p \le 10{,}000{,}000$ census ($1{,}630$ certified Theorem 3 witnesses across $\ell \in \{3, 5, 7, 11, 13, 17, 19\}$, including the minimal $\ell$-rank-$3$ witnesses $p = 4{,}019{,}207$, $8{,}124{,}503$, and $9{,}487{,}991$, plus $\ell = 17, 19$ landmarks) and the 40-theorem Lean 4.36.0 certification.
  - [paper_takemura_snf_v2.tex](paper_takemura_snf_v2.tex) — Full self-contained proofs of Theorems 1–3 (integral $\mathbb{Z}[G]$-equivariant cokernel decomposition, odd-prime comparison with $\mathrm{Cl}^-(\mathbb{Q}(\zeta_p))$, and the general $\bmod\, d$ non-isomorphism criterion).
- **Zero-Mathlib Lean 4.36.0 Formalization ([takemura_thm3_lean436/](takemura_thm3_lean436/)):**
  - **40 headline theorems** in [Solution.lean](takemura_thm3_lean436/Solution.lean) (zero Mathlib, zero `sorry`, zero `native_decide`, zero `set_option`, `warningAsError = true`, standard axioms `[propext, Classical.choice, Quot.sound]` only):
    - 7 universal algebraic & soundness theorems (`thm3_congruence_obstruction`, `thm3_cyclic_torsion_bound`, `thm3_rank2_torsion_bound`, `thm3_sl2_preserves_disc`, `thm3_prime_disc_primitive`, `thm3_primality_soundness` sound to $16\times 10^6$, `thm3_powmod_soundness`).
    - 30 zero-loop 2D Dirichlet + $\mathrm{SL}_2(\mathbb{Z})$ rank-$2$ witness certificates spanning $\ell \in \{3, 5, 7, 11, 13, 17, 19\}$ (including $(1078919, 19)$ with $361$ distinct reduced forms).
    - 3 3D rank-$3$ cube witness certificates (`thm3_rank3_witness_p4019207_l3`, `thm3_rank3_witness_p8124503_l3`, `thm3_rank3_witness_p9487991_l3`, 27 distinct reduced forms each).
  - **6 poisoned negative controls** (`neg_controls/`), all rejected.
  - **Multi-kernel replay (`verification/`):** Fresh Lean `4.36.0`, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and independent Rust kernel `nanoda_bin` logs and receipt.
- **Exhaustive Census Receipts & Generators:** `theorem3_examples_receipt.json`, `theorem3_extended_350k_receipt.json`, `theorem3_extended_1500k_receipt.json`, `theorem3_extended_10m_receipt.json`, plus portable Python scripts (`scan_theorem3_examples.py`, `scan_extended_350k.py`, `scan_extended_1500k.py`, `gen_takemura_thm3_lean.py`). The Python scripts reach $p \le 1{,}500{,}000$. The C programs that produced the $10^7$ receipt (`takemura_fast_scan.c`, `takemura_rank_c.c`) are not included; [check_census_pari.py](check_census_pari.py) recounts the whole range with PARI in a few minutes and gives the same numbers: 332,397 primes and 1,630 witnesses (1328, 240, 41, 14, 4, 2, 1 for $\ell = 3, 5, 7, 11, 13, 17, 19$), with $\ell$-rank 3 exactly at the three primes above. PARI's `quadclassunit` assumes GRH.

## Verification Boundary

Every prime, multiplicative order, gcd, primitivity, discriminant, Dirichlet-concordance, $\mathrm{SL}_2(\mathbb{Z})$-equivalence, and 2D/3D subgroup-distinctness claim in the 40 certified theorems is machine-checked end-to-end by Lean 4.36.0, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin`. The cyclotomic representation-theoretic bridges in Theorems 1–3 (Maschke semisimplicity, Iwasawa's index formula, Dirichlet's class number formula, and Gauss–Dirichlet identification of reduced-form equivalence classes with $\mathrm{Cl}(\mathbb{Q}(\sqrt{-p}))$) are proved mathematically in `paper_takemura_snf_v2.tex`.

## Replay

```bash
cd takemura_thm3_lean436
lake build
```

See `verification/VERIFICATION_RECEIPT.json` and `comparator_thm3.json` for the full multi-kernel replay logs.

## License

Code and Lean formalizations: MIT ([LICENSE-CODE](LICENSE-CODE)). Prose documentation and manuscript: CC BY 4.0 ([LICENSE-TEXT](LICENSE-TEXT)).
