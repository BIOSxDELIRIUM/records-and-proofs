# PROVENANCE: Diamonds and squares

- **Work ID:** `two-generators-abelian-groups`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T11:05:00Z`
- **Verified Date (UTC):** `2027-01-01T11:20:54Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet answers thirteen problems from Bajnok's book "Additive Combinatorics: A Menu of Research Problems" on pairs and triples of elements of finite abelian groups, most of them with one lemma on lattices, proves Conjecture C.53 (Day) with a better bound, and finds the largest noncyclic group with two generators and directed diameter at most s, for s >= 2. Earlier results are credited in the note: the case q = 2 of Theorem 1, the largest order for s >= 3 and the covering case of Lemma 7 (Ma and Zhang 2026), the cyclic case and the scaling used for Theorem 2, and the classification of perfect pairs in the language of Lee codes (Qureshi and Costa 2013). No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | Theorems 1, 3, 4, 5, the description of the extreme pairs (one session on the whole book) | 2027-01-01 | `two-generators.typ` |
| Claude Opus 5.6 | line-by-line check, the common lemma for coverings and packings, Theorem 2, the form of Theorem 6, this presentation, the program in `check` | 2027-01-01 | this folder |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| The lemma and all six theorems against the definitions, brute force in small ranges | `check/pairs.py` | all agree |
| The list of n for t = 3, 5, 7, 9 in Theorem 3 against the book | `check/pairs.py` | agrees |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, two rounds | all theorems confirmed in the first round; accepted in the second, small remarks applied |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1146` | `7c601f4c438d72a75b7bc6d0d95beed255be35c656a8fb033dfebd10193be8b2` |
| `Diamonds-and-Squares.pdf` | `347913` | `323967847a4f8c7c6bb733109ee41c9f9cc3c79d500fff1017dda132fba2a6e9` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `524` | `ddc700e145cb402b1c860297a75f806a2b260c11a25370861b7a9969fe7e8f60` |
| `README.md` | `2635` | `caf3628bc52ae929c0ce04d7124182808ace6f5383cd26b8e924fc2ab71a1811` |
| `RU.md` | `4812` | `142aefbc435071ed15219caa888d1fcff699cfabc6c1a7b647db2674e5122918` |
| `check/pairs.py` | `9067` | `df8c7334e75b621e8dd1054e44342415c54f6f4fe7ef89162809ba615620b408` |
| `two-generators.typ` | `30787` | `b09cfcbec4322b2afbbc7112e76444dfaebf456040c9c716018243009dc0b55c` |
| `verify_packet.py` | `1017` | `d6eea3ad8409dcbba8c89000c908e747ff99c2687a2fe5220667b0fae9f2e3c9` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
