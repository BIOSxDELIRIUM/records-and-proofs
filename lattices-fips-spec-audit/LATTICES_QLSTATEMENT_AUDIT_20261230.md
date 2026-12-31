# Primary Audit of `anthropics/formal-math/lattices/proof/QLStatement/` & `QL/P01/MaxSlope/Exist.lean` (2026-12-30)

**Audited revision (`[П]`):** `https://github.com/anthropics/formal-math` (`HEAD 6bb031d7`, `lattices/`, Lean `v4.34.1`)  
**Companion audits:**
- [LATTICES_SPEC_AUDIT_20261230.md](LATTICES_SPEC_AUDIT_20261230.md) (`PaperDefs/P01/Cases.lean` FIPS 203/204 specification fidelity)
- [LATTICES_DEEP_AUDIT_CRYPTO_P02_P04_20261230.md](LATTICES_DEEP_AUDIT_CRYPTO_P02_P04_20261230.md) (`CryptoDefs/`, `Challenge/Machine.lean`, `PaperDefs/P02–P04`, `Weyl/Dim.lean`)

**Scope of this Wave 6 audit:** Direct line-by-line inspection of the **non-Comparator-checked** `proof/QLStatement/` specification stack (`README.md`, `Base/Tie/Guest/Passage.lean`, `Base/Tie/Circuit/{Single,Banks}.lean`, `P01/{Performs,Ends,Witnesses,Keys/{MLKEM,MLDSA,ModuleLWE},Text/Two/Keys}.lean`, `P02/PartOne.lean`, `P03/PartOne.lean`, `P04/Main.lean`) plus `proof/QL/P01/MaxSlope/Exist.lean` and `proof/QL/Minimal/ToldDegree.lean`. Remember (`docs/departures.md:8`): `PaperDefs/` is Comparator-checked, whereas `proof/QLStatement/` — which states that named explicit programs execute the printed algorithms — is verified only by `lake build` and `#named` (`QLStatement/README.md:4-20`).

---

## 1. Executive Summary — Five New Primary Findings

1. **Zero `sorry` / `axiom` / `admit` in `proof/QLStatement/`, Transparent `#named` Hygiene (`QLStatement/README.md:17-20`):**
   Direct regex scan across the entire `proof/QLStatement/` tree confirms **0 `sorry`**, **0 custom `axiom`**, and **0 `admit`**. The `#named` command ensures unfolding named programs reaches no axiom (such as `Classical.choice`) or opaque constant outside Lean's core libraries (`README.md:17-19`). Four `implemented_by` overrides (`QL/Extract/Memo`, `QL/Host/Oblivious/Load`) affect `#eval` display only, not kernel proofs (`README.md:19-20`). Trace correspondence (`Executes` / `Performs` / `RunBy` at `Performs.lean:24`, `Passage.lean:45`) records checkpoints (`Alg.step`), coin tosses, and oracle exchanges in order while leaving intermediate classical work unconstrained (`README.md:54`); `Books : List ℕ → BinaryTree → Book` (`Banks.lean:193-197`) enforces Convention A.9 (circuit plans depend only on told sizes/tags, not input values).

2. **Explicit Exhaustive-Search Caveat Present in `QLStatement` — Omitted from Comparator-Checked `PaperDefs/P01/Cases.lean`:**
   Both `QLStatement/P01/Keys/MLKEM.lean:14-15` and `QLStatement/P01/Keys/MLDSA.lean:15-16` carry a candid header warning that does **not** appear in Comparator-checked `PaperDefs/P01/Cases.lean`:
   - `MLKEM.lean:14-15`: *"The computed constants K, d, c are so large that exhaustive search meets the time bound far beyond the degree from which success is proved."*
   - `MLDSA.lean:15-16`: *"The degree 2^30 marks where success is proved; with the computed constants exhaustive search meets the bound for the time for far larger n."*
   Because `Cases.lean:511, 526, 544` only quantifies existentially (`∃ c : ℕ, ... (time := 2 ^ (c * n.log2 ^ 2))`), any reader relying solely on the Comparator-checked statements misses that the concrete extracted `K, d, c` render the runtime bound vacuous against brute force far past `n = 2^30`.

3. **Architectural Split Between `PaperDefs/P01/Cases.lean` (Comparator-Checked) and `QLStatement/P01/Keys/` (Un-Comparator-Checked):**
   Contrary to the simplified coefficient-domain formulation in `PaperDefs/P01/Cases.lean` (which omits NTT and $q \equiv 1 \pmod n$), `QLStatement/P01/Keys/{MLKEM,MLDSA}.lean` formalizes **full FIPS 203/204 NTT and byte-level encodings**:
   - `MLKEM.lean:38-159`: `gamma`, `ntt` (Alg. 9), `nttInv` (Alg. 10), `multiplyNTTs` (Alg. 11), `baseCaseMultiply` (Alg. 12), `samplePolyCBD` (Alg. 8), `byteEncode` (Alg. 5), `byteDecode` (Alg. 6), `K-PKE.KeyGen` (Alg. 13), `K-PKE.Encrypt` (Alg. 14), with explicit `IsPrimitiveRoot ζ (2 ^ a)` (`:119, 179`, enforcing $q \equiv 1 \pmod n$).
   - `MLDSA.lean:28-146`: `ntt` (Alg. 41), `nttInv` (Alg. 42), `bitPack` (Alg. 17), `power2Round 13`, `Signing.Returns` (Alg. 7), `Signing.Accepts` (Alg. 8), `SigningIsCorrect`, `Replaces`, with explicit `IsPrimitiveRoot ζ (2 * 2 ^ a)` (`:115, 146`, enforcing $q \equiv 1 \pmod{2n}$).
   - **Signing Rejection-Sampling Caveat (`MLDSA.lean:126`):** `Replaces` proves that any signature *returned* by a round using the recovered key `(s₁, s₂', t₀')` passes verification under the original `pk`, explicitly noting: *"How often a round returns is not claimed, as in Section 12.5."*

4. **Exact Rational Fingerprints Confirming Frozen `d = 13` (ML-DSA) & Growing `d_u` (ML-KEM) Are Hard-Wired Inside `QLStatement`:**
   - **ML-DSA frozen `d = 13` noise-ratio fingerprint (`Performs.lean:330-332`, `MLDSA.lean:62-63`):**
     `SigningKeyTextsInFamilies` hard-codes constant noise-variance ratios $\omega^2$ independent of $q$ and $n$:
     - ML-DSA-44 / ML-DSA-87 ($\eta = 2$): `ωsq = 5620369 / 2 = 2810184.5`.
     - ML-DSA-65 ($\eta = 4$): `ωsq = 8430561 / 10 = 843056.1`.
     Exact rational verification confirms that for uniform $t_0 \in (-2^{12}, 2^{12}]$ ($\mathrm{Var}(t_0) = \frac{11184811}{2} = 5592405.5$) and uniform $s_1, s_2 \in [-\eta, \eta]$ ($\mathrm{Var}(s_1) = 2$ for $\eta = 2$; $\frac{20}{3}$ for $\eta = 4$):
     $$\frac{\mathrm{Var}(t_0) + \mathrm{Var}(s_2)}{\mathrm{Var}(s_1)} = \frac{11184815}{4} = 2796203.75 \quad (\eta = 2), \qquad \frac{33554473}{40} = 838861.825 \quad (\eta = 4),$$
     and multiplying by `1.005 = 201/200` gives `2810184.76875 ≈ 5620369/2` and `843056.134125 ≈ 8430561/10` (`ratio = 1.005000` to 6 digits!). Thus keeping $d = 13$ fixed as $q \ge 32736 n$ ($n \ge 2^{30}$) grows to $2^n$ is load-bearing across the entire ML-DSA proof stack — collapsing relative rounding noise to $|t_0|/q \le \frac{1}{1023 \cdot 2^{23}} < 2^{-32.9985}$ (and strictly $\le 2^{-32}$, catching that $2^{-33}$ misses by $1/1024$ at $q = 32736 \cdot 2^{30}$!), whereas at real FIPS 204 ($n = 256, q = 8380417$), Theorem 9.1's `smallNoise` inequality fails by **$110.9\times$** (raw) / **$2.71\times$** (balanced geometric mean) for ML-DSA-44 ($63.0\times / 2.84\times$ for ML-DSA-65; $89.3\times / 2.79\times$ for ML-DSA-87).
   - **ML-KEM growing `d_u` rounding-moment fingerprint (`MLKEM.lean:180-190`):**
     `MessageRecoveryInFamiliesFrom30` enforces `∀ x : ZMod q, |roundErr du x| ≤ R` (`R = 2` for ML-KEM-512/768; `R = 1` for ML-KEM-1024) and second moment `≤ 1.005 * (3076 / 3329)` (resp. `1.005 * (1281 / 3329)`). Independent exact summation over all `3329` residues confirms $\sum_{x=0}^{3328} \mathrm{roundErr}_{10}(x)^2 = 3076$ ($\max = 2$) and $\sum_{x=0}^{3328} \mathrm{roundErr}_{11}(x)^2 = 1281$ ($\max = 1$) verbatim. However, imposing this absolute rounding error cap at $q \ge 13 n$ ($n \ge 2^{30}$) forces $u\text{Bits} \ge \log_2 n + 2$ ($\ge 32$ bits for `d_u = 10`, $\ge 33$ bits for `d_u = 11`, up to $n$ bits when $q \approx 2^n$), leaving at most 1–2 low bits compressed instead of FIPS 203's constant $d_u \in \{10, 11\}$.

5. **Primary Correction & Sharpening of Schur–Weyl Slack (`proof/QL/P01/MaxSlope/Exist.lean:25-47, 231, 250, 267`):**
   Our Wave 5 audit conjectured that `Corollary_25_17`'s `5/4 * δ^2` coefficient (`PaperDefs/P01/PartThree.lean:226`) had not yet used `Weyl/Dim.lean:671` (`dimV_smul_ω_le`). Direct primary inspection of `proof/QL/P01/MaxSlope/Exist.lean:25-47` **refutes that sub-claim and localizes the actual remaining slacks**:
   - `Exist.lean:25-39` (`dimV_le_rpow`, `log_dimV_smul_ω_le`) **already** uses `dimV_smul_ω_le` (`g(δ - g) ≤ δ^2 / 4`) to obtain `3/4 * δ^2 * log(m + δ)` from `dimV^3`, and adds `1/2 * δ^2 * log(m + δ)` from `log_ddProd_le` (`:44`) to obtain `5/4 * δ^2 * log(m + δ)`.
   - The **genuine unpropagated Schur–Weyl slacks** that remain open for tightening are:
     1. `Exist.lean:231, 250, 267` (`exists_cert_over`, `exists_cert_of_duality`, `exists_certificate_of_duality`): bounds certificate size via `(2 + dualityExponent)^(δ^2)` and `(2*k*n)^(C * k^2)` using `δ^2` instead of `δ^2 / 4` (from `dimV_smul_ω_le`) or `δ(δ - 1)/2` (from `dimV_le`).
     2. `PaperDefs/P01/PartThree.lean:144` (`rankBound`) and `proof/QL/Minimal/ToldDegree.lean:35, 50` (`shape_pow`, `levelAll_shape_le`): carries `(s^2 * a + s^4)^2` and blows `s^2 * a + s^4 ≤ 2 * s^4 * a` up to `2^(C * s^8 * a^2)` (where `ad3002`'s `#70` already tightened `s^8 → s^4` and propagating `δ(δ - 1)/2` further halves `δ^2` and quarters `δ^4`).

---

## 2. Companion Machine-Verified Lean 4.36.0 Formalization

All core specification-drift inequalities, exact FIPS 203 `3076`/`1281` rounding sums, FIPS 204 `Power2Round` ($d = 13$) noise collapse ($\le \frac{1}{1023 \cdot 2^{23}} < 2^{-32.9985}$ vs. real $> 2^{-11}$ and `5620369/2`, `8430561/10` ratios), Schur–Weyl exponent tightenings (`4g(δ-g) ≤ δ^2`, `δ(δ-1)/2 < δ^2`, `shape_pow` degree collapse), and exact `ℤ[X]/(X^n+1)` negacyclic ring laws are formalized in the standalone Palomar-compatible zero-Mathlib Lean 4.36.0 + Rust `nanoda_bin` package [lattices_fips_audit_lean436/](lattices_fips_audit_lean436/).
