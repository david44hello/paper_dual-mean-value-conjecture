# The asymptotic dual Smale constant equals 1

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

The paper: [Hexagon (focused)](https://hexagonmath.org/2611.01386) · [Zenodo (focused)](https://doi.org/10.5281/zenodo.24644423) · [Hexagon (expanded)](https://hexagonmath.org/2611.01385) · [Zenodo (expanded)](https://doi.org/10.5281/zenodo.24644414) · [Palomar registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000012&version=1)

**Version:** v3 of both papers  
**Permanent records:** https://mathpreprints.org/VPHPP.KPFAJ (focused) · https://mathpreprints.org/GGYVY.VBHSK (expanded)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_dual-mean-value-conjecture/tree/v1.11/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-03-000012` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000012&version=1 registers 4 selected statements, for Theorem 1.3, the limit and the subsequence statement of part (b) in Theorem 1.2, and the attained maximum in the definition of D(P,a), on tag https://github.com/david44hello/paper_dual-mean-value-conjecture/tree/v1.11/lean ). 47 of 51 checked statements are proved unconditionally (including Theorem 1.3, the limit and the subsequence statement of part (b) in Theorem 1.2, Propositions 2.4 and 3.1, single proof steps, and three variants whose one input is proved in the same Lean files), and 4 (one step in the proof of Lemma 6.5, the counting bound of Section 6.2, and the last two steps toward Theorem 1.1 in Section 6.3) are proved from earlier estimates of Section 6 that this paper proves by hand, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Propositions 3.3, 4.2–4.4, 5.1, and 6.1, Lemmas 4.1 and 6.2–6.5, and the convergence of the full sequence in Theorem 1.2 are not formalized as stated.

What is in this repository:

- `paper/` — both papers, PDF and LaTeX source: `asymptotic_dual_smale_constant_1_v3` (focused) and `asymptotic_dual_smale_constant_1_expanded_v3` (expanded). Copyright (C) Dave Goel 2026–now. All rights reserved.

- [lean/](lean/) - the Lean 4 formalization of the paper (focused edition *The asymptotic dual Smale constant equals 1* and expanded companion *Expanded Version of "The asymptotic dual Smale constant equals 1"*). Its README says what is proved, what it takes as given, and how to verify it.
- [comparator/](comparator/) - the Lean statements with their proofs left out, and the setup that checks that the proof in `lean/` proves exactly these statements. Its README gives the one command.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2-expanded`** — [`timestamps/v2-expanded/TIMESTAMP_PROOF.md`](timestamps/v2-expanded/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-expanded/SHA256SUMS.txt`](timestamps/v2-expanded/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (4 files: PDF, TeX source) | RFC 3161 (DigiCert): `2026-12-23 02:36:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
