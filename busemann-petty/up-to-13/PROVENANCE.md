# PROVENANCE: The sixth problem of Busemann and Petty in dimensions up to thirteen

- **Work ID:** `busemann-petty-6-up-to-13`
- **Produced by:** BIOS × Delirium Research Lab; the argument and the certificates were found by OpenAI's GPT-6.3, the paper was written by Anthropic's Claude Opus 5.5
- **Date:** 1 January 2027
- **Verification class:** `computer_assisted_proof_model_reviewed`

| Who | What | Result |
|---|---|---|
| GPT-6.3, four separate runs | Proved 3 ≤ n ≤ 12 twice and n = 13 twice, with different certificates | The paper uses one proof of each part |
| Claude Opus 5.5, two separate runs | Refereed the proofs for 3 ≤ n ≤ 12 and the one for n = 13 that the paper uses, and wrote their own exact checkers | No error found; minor remarks, worked in |
| Claude Opus 5.5, writing and a separate reading | Turned the notes into the paper; a fresh run read the paper and the verifier | No mathematical error found; ten corrections of wording and notation |
| GPT-6.3, a fresh run that did not know the history | Read the finished package line by line, recomputed all 24 certificates with its own code | First version returned: one lemma was stated more generally than it was proved, and one printed number was rounded the wrong way. Both are corrected; the theorem and the certificates were not affected. A later reading of the corrected package found one wrong phrase, also corrected |
| `verify.py` | All 24 certificates, both entropy inequalities and the coverage of every dimension, in rational and ball arithmetic | All passed; it rejected all 41 deliberately corrupted inputs |
| `independent_check.py` | The same certificates by other methods | All passed; it rejected the 40 corrupted inputs that apply to it |

No person has refereed the proof, and it is not formalized. The run descriptions and review results are the lab's account. This package does not include the run logs, the research notes or the corrupted inputs. After the last reading, remarks about the lab's unpublished notes were removed from the introduction, the appendix and the bibliography of the paper; nothing in the proof changed.

| File | Bytes | SHA-256 |
|---|---:|---|
| `README.md` | `2953` | `743b448e023f06e861a83308516f441246723783ff15361a402eed5a1135717c` |
| `paper.pdf` | `249290` | `189501e7f17f641cfe20d2e4779036cbf8245281dd1ddd2abefeb3032e073c44` |
| `paper.tex` | `72365` | `79666ba08bdac71ad2762e5e093e26735454da973a723f3af72ba45f4a7bd1fd` |
| `certificates.json` | `138970` | `065a0d9cc486e93dc938de8cb0785cd5f07c7fe17f4fd7c0a1b103d044c75339` |
| `verify.py` | `38144` | `de0347af643a88c85392f9978de7409464a5a53724a59afa66e2beda5b23a0a5` |
| `independent_check.py` | `64780` | `1bd9a984f9d46f9661ea22d474b41123f2974166950ec3b8a750bfffb357981d` |

Corrections will be made by new commits with an explicit note.
