# PROVENANCE: The last five groups

- **Work ID:** `subset-sums-last-five-groups`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T10:40:00Z`
- **Verified Date (UTC):** `2027-01-01T13:50:31Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet solves Problems E.110 and E.112 of Bajnok's book Additive Combinatorics: A Menu of Research Problems: the structure theorem for the largest sets whose subset sums do not cover a group, for the two groups of order 45 and the three groups of order 125. It also lists all exceptions in the cyclic group of order 27. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | the first solution of both problems: reduction to asymmetric sets and a search with a normal form | 2027-01-01 | ideas used in Sections 3 and 4 |
| Claude Opus 5.5 | independent check of that solution by reading and by separate programs | 2027-01-01 | no file in this folder |
| Claude Opus 5.6 | the short proof with Olson's lemma, the list for order 27, the text, both programs | 2027-01-01 | this folder |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Lemmas 3 and 4 in the groups of order 15, 25, 45, 125 | `check/five.py` | as stated |
| All sets of 10 elements with incomplete subset sums in the three groups of order 27 | `check/five.py` | only Z_27 has further sets, 18 multiples of one set |
| Lemmas 5 and 6 by a search through all asymmetric sets, without Olson's lemma | `check/asymmetric.cpp` | 1, 4, 50, 300 and 1550 sets, all as stated |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, three rounds | the first round confirmed the mathematics and asked for changes in Lemma 1 and in the Russian page; the last round accepted the release |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1194` | `6ae6f0098d51d08b4259a43b48cdf30bc747557c86e51e05f1b31da002d4d8f7` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `522` | `ccea158427304717a161af041e338733ad33e9051890b64d90dbc294088d21f7` |
| `Last-Five-Groups.pdf` | `135933` | `27b13505db56b107a7e8ccb73ce7b00e40def0307cb8e31d105abba8054a4fd5` |
| `README.md` | `2298` | `d465cbc6adc146dda49ccdab3d12124222f7cb3d88cf8d16427dc91c8a3a5f64` |
| `RU.md` | `3705` | `0acc5c96bb88d09efd5a03d22538ef80a964ca16a5daa0572773a4069cce1507` |
| `check/asymmetric.cpp` | `3872` | `fedf7b3845d9c572462858b7b552e4a536d8db7173b91d02aa64dc047edaa65d` |
| `check/five.py` | `6288` | `9423ad7fe8986654719e80ea28d09da5c49675492dee688de839b9173098be0d` |
| `last-five-groups.typ` | `11758` | `a1005e7c0abdd1cd0ee5f57764efc15283fde23384c3cdd0958bb14f425911dd` |
| `verify_packet.py` | `990` | `30a57e97385753f4bdd028aceca0ef417b3a482c805beb900fb7298f1332e4ef` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
