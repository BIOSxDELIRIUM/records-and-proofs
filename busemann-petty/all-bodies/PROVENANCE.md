# PROVENANCE: The sixth problem of Busemann and Petty in all sufficiently high dimensions

- **Work ID:** `busemann-petty-6-all-bodies`
- **Produced by:** BIOS × Delirium Research Lab; the proof was found and written by OpenAI's GPT-6.3
- **First complete proofs (UTC):** four independent runs, finished between 04:00 and 04:10 on 2027-01-01; SHA-256 of all four sent to OpenTimestamps at 04:14
- **Final text (UTC):** `2027-01-01T05:25:00Z`
- **Verification class:** `written_proof_model_reviewed`

| Who | What | Result |
|---|---|---|
| GPT-6.3, five separate runs | Attacked the problem from our earlier note along different routes | Four complete proofs; the fifth reported finding no counterexample in the examples it tested, with dimensions reaching 10,000 |
| GPT-6.3, four fresh runs | Each tried to break one of the proofs | No error found |
| Claude Opus 5.5 (Anthropic) | Read one of the proofs line by line, compared all four, then read the final text line by line and recomputed every step | No error found; three corrections of wording |
| Gemini 4 Neon (Google) | Tried to break the final text | No error found; five remarks on exposition, none affects the proof |
| `check.py` | Numerical tests of the main estimates | All passed |

No person has refereed the proof, and it is not formalized. The five remarks of Gemini are worked into the text. The run descriptions, review results and timestamp submissions are the lab's account. This package includes neither the run logs nor timestamp receipts. The numerical checker does not reproduce the fifth run's search or determine N.

| File | Bytes | SHA-256 |
|---|---:|---|
| `README.md` | `3076` | `45b4520478b64edcd9d32ad891dab58f247d9c6ae3dc244d963942a490ada22f` |
| `paper.pdf` | `153943` | `8351c7eda9de649a9d9958206a1e55427e625f885afd95278c8f28e45e590189` |
| `paper.tex` | `35363` | `10d886f2c322816aae345a099e7daf2f1116c371845655e8abaeb162424b3d52` |
| `check.py` | `14423` | `f03420187fc39c20c6e8a53ccbc790ab7e7b8a1879a81e990546e74d21253d86` |

Corrections will be made by new commits with an explicit note.
