# PROVENANCE: Arithmetic does not obstruct the missing Moore graph

- **Work ID:** `moore57-extension-theorem`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6; reviews by Gemini 4 Neon and GPT-6.3 Astra)
- **Discovery Date (UTC):** `2026-12-31T21:37:51Z`
- **Verified Date (UTC):** `2027-01-01T05:23:09Z`
- **Verification Class:** `formal_plus_computation`
- **Public Status:** `published: 2027-01-01`

The packet proves neither existence nor non-existence of a Moore graph of degree 57. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| Claude Opus 5.6 | theorems, proofs, graph on 23 branches, certificates, Lean file, programs, text | 2026-12-31 to 2027-01-01 | this folder |
| Gemini 4 Neon | three reports, four gaps found | 2027-01-01 | described below |
| GPT-6.3 Astra | one report and a blind check of the package | 2027-01-01 | described below |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Lattice of rank 3250, positivity, lattice to graph | Lean 4.36.0, Mathlib `fc4f59e577fe` | compiled, axioms `propext`, `Classical.choice`, `Quot.sound` |
| The same proofs | leanchecker 4.36.0; nanoda 0.4.17 (independent kernel) | no errors, 6171 declarations |
| The same lattice, independent exact program | `check/lattice18.py` | 15 of 15 properties |
| Gluing construction for five small graphs | `check/extension_examples.py` | all properties hold |
| Graph on 23 branches, group used | `check/partial_graph.py` | passed |
| Graph on 23 branches, group not used | `check/second.cpp` | passed |
| No 24th branch | `check/maximal.py`, `check/second.cpp` | 0 possible leaves in both |
| Duality formulas (Proposition 7) on the Hoffman–Singleton graph | `check/duality_hs.py` | 128 sets of branches, 2 roots |
| Sign identity on two Moore graphs | `check/sign_identity.py` | 0 violations |
| Everything above except Lean in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Local condition for the complement | `check/complement.py` | 48 relations, rank 48, homomorphism vanishes on all |
| Fractional test, degree 7 | `check/fractional7.py`, `check/fractional7_second.py` | 203 systems, 202 integral certificates, 1 partition, in two independent programs |
| Fractional test, first 17 branches of the example | `check/fractional57.cpp` | certificate valid: every set at most -67, total 56 x 6825 |
| Text read by models of two other families | Gemini 4 Neon, three reports; GPT-6.3 Astra, one report | see below |

Three hostile reports on the English text were obtained from Gemini 4 Neon on 1 January 2027. The first confirmed Theorems 1, 2, 4 (a), 5 (b), 6 and Proposition 7 and found four gaps: the local comparison ignored the vector j, the complement of the partial graph could have been an even lattice, the list of properties of the leaf graph omitted that leaves of one branch are not adjacent, and a term was missing in the matrix form of Proposition 8. All four were repaired; the repair led to Lemma 3 and Theorem 4 (b). The second report judged every theorem, the lemma and the proposition valid and objected to the wording of the introduction and of one sentence in Section 4, which was changed. A third report covered the new Section 5 on the fractional test. It confirmed the necessity of the test, the duality argument, the matrix identity and the case of 17 branches, asked for the missing step that links the surviving graph of degree 7 to the Hoffman-Singleton graph, and rejected an unproved remark about other graphs on 17 branches. The step was added. The remark turned out to be false (several cyclic systems on 17 branches pass the test numerically) and was replaced. No human outside the lab has reviewed the text.

A fourth report, by GPT-6.3 Astra, recomputed the lattice, the partial graph, both parts of Theorem 6 and the constants of Theorem 4 with its own programs. It confirmed the theorems and asked for corrections that are included here: the convention for the matrix in `data/lattice18.json`, the missing words "no edges inside a branch" in Theorem 6 (a), an imprecise sentence in Step 5 of Theorem 4, the scope of the Lean statement, a misleading diagnostic in `check/maximal.py`, and references for Proposition 7 and for the group of the Hoffman–Singleton graph.

### Not formalised

Theorem 4 uses the local–global principle for quadratic forms (O'Meara, 63:21 and 66:3). Theorem 1 (c) uses the theorem of Elkies. Both are quoted. Theorem 5 (b) is computer-assisted.

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `Arithmetic-and-the-Missing-Moore-Graph.pdf` | `287531` | `21e0dcc9943bfdae25e9c450fea43cd6f0de6493a19287d501ebadc7298b7d8e` |
| `CITATION.cff` | `1187` | `3d5071a1504834f1df668fcadc194a6df4864688a4e1f89add785305aeb870e5` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `596` | `078232ff02bd13396cab4ee4c4d574fb63a1ab68c24c980a05fc305d7bc12696` |
| `README.md` | `6606` | `87ee103fc65bb4a7db8405c335b951364dc826d6dde5ba2535c2d3f4f272bd2e` |
| `RU.md` | `6359` | `9fd6c2d2fb4efb4969f69c69945023d44fe7d3e857cb38ba524ba10ee800fcd7` |
| `arithmetic-moore57.typ` | `32614` | `576fd81b2c49b78dbd26f03a6b205da9ba2396a86de3658c2f10c97d4c5d2d1a` |
| `check/complement.py` | `2573` | `9861f300aa25aae84c9a9b26038d6b21e73f7dbd189542e0a626ae907bf6864e` |
| `check/duality_hs.py` | `1971` | `cb7f323b1bfdb40107629541501d2b920f653de4d71c767b8780dc1800b1cfd4` |
| `check/extension_examples.py` | `8219` | `4e9e0797d629d57ba555c5a87cbf0726b381ddacc06e84197b031e94bfd2e857` |
| `check/fractional57.cpp` | `4693` | `9af09c378932e63eb172ab3628fb75728ee8fd8d72e41fd2c510efd554cb9b39` |
| `check/fractional7.py` | `5833` | `6c7013fe3cc234a65fe362b80a874cc99e29375b8c94e9ca9c6ca75bb29d0061` |
| `check/fractional7_second.py` | `3769` | `c2676054b9fa872752452961f7f83ad55817f4da4a2cbb21f8be6d31965fd6c4` |
| `check/latin_parity.py` | `1707` | `f7fd6fd869600d65cba4d59243a8bef6782576e2cea15985f70b8ed3d99b36b2` |
| `check/lattice18.py` | `3907` | `22c8a0fb45eedb8d1f2face9872837f9631f28ac58e01744cd36b1c0b5dd72f9` |
| `check/maximal.py` | `3271` | `1ceccdef73f9dd63cf034ae06efffb6cf6e84f9819125319a7d7cdbe7ef2537c` |
| `check/partial_graph.py` | `4464` | `6d07acea2a5e4814584f7eed884f41626e397d72ab2d7e29daaa15a8d5c79bb9` |
| `check/second.cpp` | `4754` | `74c15d69c33ca6756901ea70be0bf22403b7d89f17b8b5ccae2fab4863d0f1af` |
| `check/sign_identity.py` | `3515` | `7351a5ef9e340038d6022f87914518003742b97c48af26e5d73cbc9282906a71` |
| `check/whole_graph_conditions.py` | `2586` | `1191ed131d5d3c42e9e166e91ffe744f41f6dd6a3c6d6aeb97dca92e82779a64` |
| `data/degree7_weights.json` | `54195` | `1cceb959e0e61c112a769d7d1a00190f740c3fad366dc38905682cb242d964ae` |
| `data/lattice18.json` | `3323` | `64377222ad7d1fd1e31a913fc0b221a38d88a120ed417a178b64a15a7b933170` |
| `data/partial17_weights.txt` | `65520` | `7c85dbf3e4eecf4e9ccd8b4d1a516ad53385ff7dd996dbf0b7f61c2dcfe943c7` |
| `data/partial20_matchings.txt` | `30973` | `9a83f174981724bcf4d2faecfadc10535b87b1d886269251b436eaf43e674244` |
| `data/partial21_matchings.txt` | `34243` | `d1227ad7ca2e1321c386af084bd08c1a68412e7c56ec89f8c8c3421656e1caa1` |
| `data/partial22_matchings.txt` | `37677` | `764b58e8ca72cd75b97d6b5b840236f500ecda82ff8b8e38580c4f8623ea95b0` |
| `data/partial23_matchings.txt` | `41275` | `3478c465ddb1254d43e058ac64e6fa0d135cda0cdb76ee7db10b46e63670682d` |
| `data/partial23_voltages.txt` | `1522` | `d5019ce1e98ead03b6d44854b6921d5df208d99022ce5055df902fdc605b7d25` |
| `lean/MooreLattice.lean` | `19073` | `59cbec9f68c2db9a94bc53c38444e91bd963a912eb76575dba8d5fcf73fd08f5` |
| `lean/MooreLattice.log` | `489` | `58ab52f4c02421632600810efc88f0c98ab66ab2b58e4c2d2e86866bb59c70b1` |
| `lean/MooreLattice.nanoda.log` | `223` | `ed48d255371843f9252e920f48b8b18d757cb3c19540d30cfa024f3829123647` |
| `tools/make_degree7_weights.py` | `1296` | `6a63871c09f1e42a60307ab086c12b554e07d6da9294d886846c8729dbdb78ce` |
| `verify_packet.py` | `3241` | `349b5e5d126c053474fa9cc975a9656fbce020b4f435771dcd453a378a85c378` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication. The search programs are not included.
