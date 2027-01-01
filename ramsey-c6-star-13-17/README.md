# Lean proofs of $R(C_6,K_{1,n})=n+5$ for $13\le n\le17$

**Correction (1 January 2027).** We incorrectly described these five cases as open. [Tomasz Dzido (2026, §4.4, Table 3 and Theorem 2, p. 2180)](https://www.sciencedirect.com/science/article/pii/S1877050926034460) gives all five values. Our contribution here is a Lean formalization.

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-import Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Summary of Formalized Theorems

In [`RC6Star.lean`](RC6Star.lean), `RC6Star.IsRamseyC6Star n N` asserts both:
1. **Lower bound ($R > N - 1$):** there exists a symmetric, irreflexive two-coloring of $K_{N-1}$ (on `Fin (N - 1)`) containing neither a red $C_6$ nor a blue $K_{1,n}$;
2. **Upper bound ($R \le N$):** every symmetric, irreflexive two-coloring of $K_N$ (on `Fin N`) contains either a red $C_6$ or a blue $K_{1,n}$.

[`fidelity_tail_7034413.lean`](fidelity_tail_7034413.lean) adds an independent textbook-definition bridge `VerifyComb4Fidelity.bridge` translating `RC6Star.IsRamseyC6Star n N` into `TextIsRamsey n N` stated directly in terms of injective maps `Fin 6 -> Fin N` (simple 6-cycle) and `Fin n -> Fin N` (star leaves distinct from the center).

| Lean Declaration (`RC6Star.lean`) | Formal Statement | Ramsey Value |
|---|---|---|
| `RC6Star.R_C6_K1_13_eq_18` | `IsRamseyC6Star 13 18` | $R(C_6, K_{1,13}) = 18$ |
| `RC6Star.R_C6_K1_14_eq_19` | `IsRamseyC6Star 14 19` | $R(C_6, K_{1,14}) = 19$ |
| `RC6Star.R_C6_K1_15_eq_20` | `IsRamseyC6Star 15 20` | $R(C_6, K_{1,15}) = 20$ |
| `RC6Star.R_C6_K1_16_eq_21` | `IsRamseyC6Star 16 21` | $R(C_6, K_{1,16}) = 21$ |
| `RC6Star.R_C6_K1_17_eq_22` | `IsRamseyC6Star 17 22` | $R(C_6, K_{1,17}) = 22$ |

## Scope, Trust Boundary, and Literature Context

- **Trust boundary:** All five exact values are unconditionally proved inside pure zero-import Lean 4.36.0 and independently replayed through `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin` (see [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json) and [`verification/nanoda.log`](verification/nanoda.log)). The Rust solvers [`sms_c6.rs`](sms_c6.rs) and [`verify_no_shortcuts.rs`](verify_no_shortcuts.rs) and Python scripts [`verify_rc6.py`](verify_rc6.py) / [`verify_7034413.py`](verify_7034413.py) are corroborative only and are not proof assumptions.
- **Negative controls:** [`negative_control.lean`](negative_control.lean), [`neg_7034413_star.lean`](neg_7034413_star.lean), and [`neg_7034413_c6_n16.lean`](neg_7034413_c6_n16.lean) mutate the lower-bound colorings to create a red $C_6$ or blue $K_{1,n}$ and are strictly rejected by Lean.
- **Earlier results.** [Radziszowski’s survey (revision 18)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf) records the cases through $n=11$ and Sun and Shao’s value 17 for $n=12$. Dzido’s Theorem 3 extends the stated range to $13\le n\le32$ using unpublished extremal graph data. The Lean proofs here cover only $13\le n\le17$.

## Reproducibility

```bash
bash verify.sh
```
