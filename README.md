# The asymptotic dual Smale constant equals 1

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/VPHPP.KPFAJ  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25581500  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.24644423  
**Hexagon Math:** https://hexagonmath.org/2611.01386

## Abstract

The dual Smale mean value conjecture, posed independently by T. W. Ng (2007) and by V. N. Dubinin and T. Sugawa (2009), states that every complex polynomial P of degree d >= 2 has, at each regular point a, a critical point c with |P(c)-P(a)| >= |c-a| |P'(a)|/d. Previously it was proved in the published literature only for d <= 7, and general lower bounds fell short by a factor of order d. We prove the conjecture in every sufficiently large degree, with strict inequality unless all critical points coincide (the degree threshold is not effective). We also show that the asymptotic dual Smale constant equals 1, together with a rigidity theorem for asymptotically extremal polynomials, and we prove a lower bound within a factor 5/2 of the conjecture in every degree.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_dual-mean-value-conjecture/tree/v1.11/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry PALOMAR-2026-12-03-000012 v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000012&version=1 registers 4 selected statements, for Theorem 1.3, the limit and the subsequence statement of part (b) in Theorem 1.2, and the attained maximum in the definition of D(P,a), on tag https://github.com/david44hello/paper_dual-mean-value-conjecture/tree/v1.11/lean ). 46 of 51 checked statements are proved unconditionally (including Theorem 1.3, the limit and the subsequence statement of part (b) in Theorem 1.2, Propositions 2.4 and 3.1, single proof steps, some with inputs that the same Lean files prove, and three variants whose one input is proved there too), and 5 (the final contradiction in the proof of Proposition 6.1, one step in the proof of Lemma 6.5, the counting bound of Section 6.2, and the last two steps toward Theorem 1.1 in Section 6.3) are proved from earlier estimates of Section 6 that this paper proves by hand, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Propositions 3.2(a),(b), 3.3, 4.2–4.4, 5.1, and 6.1, Lemmas 2.1, 4.1, and 6.2–6.5, and the convergence of the full sequence in Theorem 1.2 are not formalized as stated.

## Contents

- `paper/asymptotic_dual_smale_constant_1_v4.pdf`: the paper (v4, 28 pages).
- `paper/asymptotic_dual_smale_constant_1_v4.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `paper/asymptotic_dual_smale_constant_1_expanded_v3.pdf`, `paper/asymptotic_dual_smale_constant_1_expanded_v3.tex`: our paper *Expanded Version of "The asymptotic dual Smale constant equals 1"* (v3), https://mathpreprints.org/GGYVY.VBHSK, https://doi.org/10.5281/zenodo.24644414, https://hexagonmath.org/2611.01385.
- To check the Lean files: install Lean with [`elan`](https://github.com/leanprover/elan), then `cd lean && bash scripts/check.sh`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2-expanded`** — [`timestamps/v2-expanded/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dual-mean-value-conjecture/blob/main/timestamps/v2-expanded/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-expanded/SHA256SUMS.txt`](https://github.com/david44hello/paper_dual-mean-value-conjecture/blob/main/timestamps/v2-expanded/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dual-mean-value-conjecture/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_dual-mean-value-conjecture/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dual-mean-value-conjecture/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_dual-mean-value-conjecture/blob/main/timestamps/v3/SHA256SUMS.txt) (4 files: PDF, TeX source) | RFC 3161 (DigiCert): `2026-12-23 02:36:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dual-mean-value-conjecture/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_dual-mean-value-conjecture/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 21:40:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981353** (`2026-12-23 21:57:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
