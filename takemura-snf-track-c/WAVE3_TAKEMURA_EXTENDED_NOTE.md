# Takemura SNF Track C — Wave 3 Extended Search & Dual-Kernel Lean 4.36.0 Certification (2026-12-30)

## 1. Extended Theorem 3 Witness Scan ($p \le 350{,}000$)
- **Script:** `scan_extended_350k.py`
- **Receipt:** `theorem3_extended_350k_receipt.json`
- **Scope:** $15{,}031$ primes $p \equiv 3 \pmod 4$ up to $350{,}000$, $\ell \in \{3, 5, 7, 11, 13\}$ ($75{,}155$ pairs checked; $25{,}595$ passed $d > 1$ and $\ell \nmid 2pm$; $10{,}605$ distinct primes had full reduced binary quadratic form tables enumerated in $6.94\,\mathrm{s}$).
- **Result:** **57 verified Theorem 3 witnesses** (every witness cross-verified by both Dirichlet form composition and ideal-HNF composition plus exact Fekete–Dirichlet identity $\widetilde{F}(-1) = -p\,h(-p)$):
  - **48 at $\ell = 3$** (extending the 13 witnesses for $p \le 100{,}000$).
  - **5 at $\ell = 5$:**
    - `p = 38047` ($d = 2, h = 75, \mathrm{Cl}[5^\infty] \cong (\mathbb{Z}/5\mathbb{Z})^2$)
    - `p = 112643` ($d = 16, h = 75, (\mathbb{Z}/5\mathbb{Z})^2$)
    - `p = 127103` ($d = 2, h = 225, (\mathbb{Z}/5\mathbb{Z})^2$)
    - **`p = 258563`** (safe prime $m = 129281$, $d = 32320$, $h = 125$, **$\mathrm{Cl}[5^\infty] \cong \mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/25\mathbb{Z}$ — first non-elementary $\ell = 5$ Theorem 3 witness!**)
    - `p = 260879` (safe prime $m = 130439$, $d = 65219$, $h = 525$, $(\mathbb{Z}/5\mathbb{Z})^2$)
  - **4 first-ever $\ell = 7$ witnesses:**
    - **`p = 149519`** (safe prime $m = 74759$, $d = 37379$, $h = 637$, $(\mathbb{Z}/7\mathbb{Z})^2$)
    - **`p = 185723`** (safe prime $m = 92861$, $d = 18572$, $h = 147$, $(\mathbb{Z}/7\mathbb{Z})^2$)
    - **`p = 226691`** ($d = 4$, $h = 245$, $(\mathbb{Z}/7\mathbb{Z})^2$)
    - **`p = 240347`** ($d = 4$, $h = 147$, $(\mathbb{Z}/7\mathbb{Z})^2$)
  - Zero witnesses found for $\ell \in \{11, 13\}$ up to $350{,}000$.

## 2. Standalone Zero-Mathlib Lean 4.36.0 + Rust `nanoda_bin` Formalization
- **Generator:** `gen_takemura_thm3_lean.py`
- **Package:** `takemura_thm3_lean436/` (`TakemuraThm3/Core.lean`, `TakemuraThm3/Witnesses.lean`, `TakemuraThm3.lean`, `Solution.lean`)
- **Challenge / Comparator / Negative Controls:** `Challenge_thm3.lean`, `comparator_thm3.json`, `takemura_thm3_neg_controls/{Poisoned4027.lean,Poisoned3299BadForm.lean,PoisonedSorry.lean}`
- **Scope (28 headline theorems, zero Mathlib, zero `set_option`, zero `sorry`, zero `native_decide`):**
  - 6 universal algebraic & soundness theorems (`thm3_congruence_obstruction`, `thm3_cyclic_torsion_bound`, `thm3_sl2_preserves_disc`, `thm3_prime_disc_primitive`, `thm3_primality_soundness`, `thm3_powmod_soundness`).
  - 22 certified Theorem 3 witnesses (all 14 paper witnesses for $p \le 100{,}000$ plus all 8 new $\ell \in \{5, 7\}$ witnesses up to $p \le 350{,}000$), verified via zero-loop Dirichlet concordance + explicit $\mathrm{SL}_2(\mathbb{Z})$ unimodular equivalence certificates and proved binary-tree primality (`isPrimeSound`).
- **Receipt (`VERIFICATION_RECEIPT_THM3.json`):**
  - `reward = 1.0`, `all_gates_passed = true`, `theorem_count = 28`
  - `lake build` (`warningAsError = true`): `rc = 0`
  - `axioms`: `rc = 0`, `bad_axioms = []` (standard Lean axioms only)
  - `lean4_soundness_gate.py --strict`: `PASS`, `findings_total = 0`, `theorems_analyzed = 58`, `receipt_sha256 = a2a55548ab00067f8e66795362b23916256c047c6772bcd4cddd41cddce0f7ac`
  - `leanchecker`: `rc = 0`; `leanchecker-paranoid`: `rc = 0`
  - Rust `nanoda_bin`: `rc = 0`, `export_lines = 249171`, `export_sha256 = 18bfd744006bfad914167d4718c24f42719493743d6666a9a36bafad3f843538`
  - `challenge_solution_parity`: `28/28 DEF_EQ`
  - `negative_controls`: `3/3` strictly rejected (`Poisoned4027.lean`, `Poisoned3299BadForm.lean`, `PoisonedSorry.lean`).
