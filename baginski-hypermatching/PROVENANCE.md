# PROVENANCE — Non-isomorphic witnesses for small hypermatchings (Lean 4.36.0)

- **Work ID:** `helium:baginski-hypermatching-2225453`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/baginski-hypermatching`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-25T12:30:00Z`
- **Verified Date (UTC):** `2026-12-31T02:30:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Zero-import Lean 4.36.0 certificates showing non-uniqueness of clique-free hypergraph witnesses for hypermatching Ramsey numbers N(n*K_r^r, l; 2) = N(n*K_r^r, l; Z_n) = (r+1)n - 1 for four small parameter tuples (n,r,l) in {(2,2,4), (2,2,5), (3,2,4), (2,3,5)}, plus matching lower-bound non-arrowing proofs and independent kernel replay via leanchecker and nanoda. Cases (2,2,4) and (2,2,5) follow from Theorem 10 of Burr, Erdos and Lovasz (1976).

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (combinatorics formalization lane) | Constructed zero-import Lean 4.36.0 proof, negative controls, and independent verification scripts | `2026-12-25T18:06:19Z` | `Baginski2225453.lean` |
| Independent Multi-Kernel Replay Pipeline (Lean 4.36.0 + leanchecker + leanchecker-paranoid + nanoda_bin) | Re-compiled from clean source, exported headline declarations via leanexport, verified 2900 declarations with strict standard axioms only | `2026-12-31T02:30:00Z` | `verification/VERIFICATION_RECEIPT.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-import Lean 4.36.0 compilation (zero sorry/native_decide/ofReduceBool) | lean 4.36.0 | PASS | `verification/lean_compile.log` |
| Independent C++ kernel replay (standard + paranoid) | leanchecker + leanchecker-paranoid | PASS | `verification/VERIFICATION_RECEIPT.json` |
| Independent Rust kernel replay (2900 declarations, unpermitted_axiom_hard_error=true) | nanoda_bin | PASS | `verification/nanoda.log` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `Baginski2225453.lean` | `80547` | `3129513b646212c3728a3a409f44050f3206d5e3c1ced9715857dad315765a92` |
| `CITATION.cff` | `1480` | `c8bf3da8d4cf1f02b80e7febc786de6d158384741e389927e3be000788df389d` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `997` | `9dd987c5b07018a858fb470ebb82bf6ebf218540a68048600f4b6b809a99cd76` |
| `README.md` | `4417` | `d5112ab520e78c90586719ee61b95baa318ff4339f102c3532f389640993e1b6` |
| `extract_certs.py` | `10892` | `b1fdb51a080c52a10cf7b687c25d82351325a010fc0572c78b69890d5bb135c5` |
| `gen_lean.py` | `75551` | `336c28dc9208094c67646bc30683a99256c522fe95a6a63d7ba2f9eb88223cce` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `neg_2225453.lean` | `644` | `6238a861f4bbd24cedd8b51c745bfc0e5744c757bcc62ce3c1069e5b3154207a` |
| `results.json` | `20855` | `fb0617b0d49eb8f78272403e92a5a72469011d7be15f88315cfce8bb2cb47d92` |
| `run_negative_controls.py` | `5922` | `f3d725737e7a893e6d14293ce5b1e1d623f71af6efbc38fadabdd48d4692b095` |
| `solver_cegar.py` | `31467` | `2056274afa8d78e7ec3b6e07b4f5ec4b03b874b3a647a84ed62b13e8c3a15070` |
| `verification/VERIFICATION_RECEIPT.json` | `1627` | `9fba82ba60bfdae33b7fe9e4487d81520c83df2e51a597f069aa1344d7bb31b7` |
| `verification/lean_compile.log` | `1069` | `21d6d8fd8dd290a4e379dd16e561c5f8976dcbf7e9dbe7220f288933f0f14b88` |
| `verification/nanoda.log` | `7893` | `901b86581eb6d2d18dc959b0e0b50c6c9c11be03dcf7708ade9a5ff5d2afa2ab` |
| `verify.sh` | `780` | `170e24ba0e5d79c03d8bcaa0615f8f58b1e179665d7d26b90bb24093911572e0` |
| `verify_2225453.py` | `15121` | `503888348930183e8394d0c6faf87f44902f230e7b3c1bbe3ca282a669c7fa09` |
| `verify_cegar_fast.c` | `27039` | `0a5d070ed9c7c7c2f34378260737f2d622b4905d53a57475805ba151296200bf` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. No Zenodo deposit, no GitHub Release, no third-party PR.
