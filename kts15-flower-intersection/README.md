# Chang & Lo Faro (2003) Flower Intersection Problem for $\mathrm{KTS}(15)$ ($r = 7$): $IR^*[7] = J[7] \setminus \{22\}$

**Correction (1 January 2027).** This page read as if the determination of $IR^*[7]$ were ours. The positive cases are proved in the main theorem of [Chang and Lo Faro (2003)](https://www.sciencedirect.com/science/article/abs/pii/S0378375801002828), which left only 22 undecided for $r=7$. The exclusion of 22 follows from computations published earlier: [Amjadi and Soltankhah (2017), proof of Lemma 4](https://www.researchgate.net/publication/317753160) and [Grannell, Griggs and Murphy (1999), appendix](https://grannell.net/Papers/SWITCH2.pdf#page=16), which cover the two possible trade types. We found no earlier explicit statement of this conclusion for two systems. Our contribution here is a Lean formalization and an independent check.

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-import Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Summary of Formalized Theorems

Chang and Lo Faro (2003, *J. Statist. Plann. Inference* 110(1–2):159–177, `10.1016/s0378-3758(01)00282-8`) investigated the flower intersection spectrum $IR^*[r]$ for Kirkman triple systems $\mathrm{KTS}(2r+1)$, leaving $r \in \{7, 13, 16, 19\}$ open. For $r = 7$ ($v = 15$, 35 total triples, 7 triples in a fixed flower, 28 non-flower triples), the positive cases of Chang and Lo Faro and the exclusion of 22 give $IR^*[7] = \{0, 1, \dots, 21, 24, 28\} = J[7] \setminus \{22\}$.

The following components are unconditionally proved in zero-import Lean 4.36.0 and independently replayed through `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin`:

| Lean File & Declarations | Formalized Result |
|---|---|
| [`Kts15TradeBounds.lean`](Kts15TradeBounds.lean): `Kts15TradeBounds.trade_volume_forbidden`, `kts15_forbidden_standard` | Every non-empty Steiner triple trade has volume $\notin \{1, 2, 3, 5\}$; consequently, no pair of $\mathrm{KTS}(15)$ sharing a flower can share $k \in \{23, 25, 26, 27\}$ non-flower triples. |
| [`Kts15Witnesses.lean`](Kts15Witnesses.lean): `Kts15Flower.ktsClass0_valid..6_valid`, `wit0_valid..21_valid`, `wit24_valid`, `wit28_valid`, `cwit0_valid..19_valid`, `cwit28_valid` | Kernel verification of all 7 canonical $\mathrm{KTS}(15)$ classes, all 24 achievable flower-intersection witness pairs ($k \in \{0..21, 24, 28\}$, i.e., `commonCount = k + 7`), and all 21 resolution-compatible pairs. |
| [`Kts15K22Sound.lean`](Kts15K22Sound.lean): `Kts15K22Sound.checkCert_sound` | Soundness theorem: whenever `checkCert t1 t2List lo hi days blks cert = true` under valid extension invariants, no $t_2 \in \mathrm{t2List}$ extends to a resolvable system (`¬ IsResolvable`). |
| [`Kts15K22T0.lean`](Kts15K22T0.lean): `Kts15K22T0.t0_cfg0_unsat` .. `t0_cfg37_unsat` | All 38 $T_0$-orbit refutation certificates for $k = 22$ verified directly inside the Lean 4.36.0 kernel and replayed through `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin`. |

## Honest Trust-Boundary Separation & Open Cases

- **Lean-certified (independent multi-kernel):** Universal trade-volume exclusion ($k \notin \{23, 25, 26, 27\}$), all 7 $\mathrm{KTS}(15)$ classes, all 24 achievable witness pairs, 21 resolution-compatible pairs, soundness `checkCert_sound`, and all 38 $T_0$ $k = 22$ refutation certificates (`Kts15K22T0.lean`) are kernel-proved in Lean 4.36.0 and replayed through `leanchecker` + `nanoda_bin` (see [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json)). All three Lean negative controls (`Kts15NegCtrl.lean`, `Kts15K22T0NegCtrl.lean`, `neg_ctrl_1895860.lean`) are strictly rejected.
- **Rust / Python verified (not fully replayed inside Lean kernel):** Classification of 6-block Steiner trades into the two isomorphism types ($T_0, T_1$), canonical orbit/day enumeration (`emit_k22_lean.rs`, `emit_k22_t1.rs`: 2 $T_0$ orbits / 38 configs and 17 $T_1$ orbits / 1,792 configs), and execution of all 1,830 refutation trees (including the 17 emitted Lean certificate files under `t1_certs/orb00.lean..orb16.lean`) are verified by [`verify_k22_all.py`](verify_k22_all.py) and [`verify_1895860.py`](verify_1895860.py).
- **Open cases:** Only $r = 7$ ($\mathrm{KTS}(15)$) is settled here; $r \in \{13, 16, 19\}$ remain open and are not claimed.

## Reproducibility

```bash
bash verify.sh
```
