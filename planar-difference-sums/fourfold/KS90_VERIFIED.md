# Krasikov–Schönheim (1990) Bibliographic Verification (`Zbl 0862.05013`)

**Verified (UTC):** `2026-12-31T01:07:42Z` (zbMATH Open REST API v1, live primary query)

## 1. Primary zbMATH Open Records

### 1.1 Krasikov–Schönheim (1990) — `Zbl 0862.05013`
- **Endpoint:** `https://api.zbmath.org/v1/document/0862.05013` (`HTTP 200`, `zbmath_url: https://zbmath.org/975324`)
- **Document ID:** `975324` · **Identifier:** `0862.05013`
- **Authors:** I. Krasikov, J. Schönheim
- **Title:** *A problem on complete difference sets*
- **Source:** *Congressus Numerantium*, Vol. **76**, pp. **35–42** (1990), ISSN `0384-9864`, Combinatorial Press, Winnipeg, MB
- **MSC 2020:** `05B10` · **Contribution type:** `summary` (author summary)
- **Verbatim `editorial_contributions[0].text`:**

> Summary: If $D^*$ is the set of nonzero elements of the complete plane difference set $\{0,d_1,d_2, \dots, d_k\}$ then at least $k^2-2$ members of $Z_{k^2 + k+1}$ can be written as the sum of exactly three, not necessarily different members of $D^*$. It is conjectured that 0 is always representable in this way and also that for sufficiently large $k$, perhaps $k>8$, every element $g$ of $Z_{k^2 + k+1}$ is representable. We could not decide whether $4D^* =Z_{k^2+ k+1}$ is true but it turned out that $5D^*= Z_{k^2+ k+1}$ provided $k>2$.

### 1.2 Corroborating Record: Lindström (2002) — `Zbl 0997.05016`
- **Endpoint:** `https://api.zbmath.org/v1/document/0997.05016` (`HTTP 200`, `zbmath_url: https://zbmath.org/1740676`)
- **DOI:** `10.1006/eujc.2000.0463` · **Venue:** *European J. Combin.* **23** (2002), no. 1, 43–44
- **Reviewer:** Giovanni Ferrero (Parma) (`contribution_type: review`), explicitly citing `document_id: 975324` (`Krasikov, I.; Schönheim, J., 1990`).
- **Scope:** Proves $0 \in 3(D-d)^*$ (threefold sum), not $5D^*$.

*(Note: The full print text of Congressus Numerantium 76 (1990), 35–42 was not directly inspected; all verbatim checks rest strictly on the zbMATH Open records `Zbl 0862.05013` and `Zbl 0997.05016`.)*

## 2. Claim-by-Claim Verification

| Claim / Quote | Status | Primary Evidence (`Zbl 0862.05013`) |
|---|---|---|
| `"We could not decide whether 4D* = Z_{k^2+k+1} is true"` | **VERIFIED VERBATIM** | Exact match in `Zbl 0862.05013` |
| `"perhaps k > 8"` | **VERIFIED VERBATIM** | Exact match in `Zbl 0862.05013` |
| `$5D^* = Z_{k^2+k+1}$` provided `$k > 2$` | **VERIFIED (author summary)** | Exact match: `but it turned out that 5D* = Z_{k^2+k+1} provided k > 2` |
| `0 \in 3D*` proved by Lindström (2002) | **VERIFIED** | `Zbl 0997.05016` (`10.1006/eujc.2000.0463`) |

## 3. Consistency with Package Preprint

In `fourfold_planar_difference_sets.tex` (SHA-256 `54429a3a21dbe98d3c0ab04abff476307ed86940dc789488e2b05f488f8742a6`), Remark `\label{rem:bib}` (lines 89–96, line 93) attributes `$5D^* = \Z/v\Z$` for `$k > 2$` and the undecidability of `$4D^*$` strictly to `[KS90]` via `Zbl 0862.05013`, and `$0 \in 3(D-d)^*$` to `[Lin02]` via `Zbl 0997.05016`.
