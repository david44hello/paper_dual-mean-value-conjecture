# Audit notes and paper alignment

The [claim map](CLAIM_MAP.tsv) and [audit report](AUDIT.md) track the formal statements in `DualSmale/Paper/Statements.lean` against the `v1.10` focused edition *The asymptotic dual Smale constant equals 1* and its expanded companion *The asymptotic dual Smale constant equals 1, and other miscellanea* (both dated November 29, 2026).

## Frozen `v1.10` paper versions

Line references in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) match the frozen `v1.10` focused edition TeX source; mathematical Sections 2–6 (lines 277–987 of the focused edition TeX and lines 352–1062 of the expanded edition TeX, offset `+75`) are byte-identical across both editions (`88,984` bytes). The additional expanded-edition results (Theorems 1.4–1.6, Sections 7–9) are outside the Lean formalization scope.

- **Focused edition `v1.10` PDF (*The asymptotic dual Smale constant equals 1*, 26 pp., concept DOI `10.5281/zenodo.24644423`):**
  - MD5: `8de5b103df9692dce27b5d969bca0fee`
  - SHA-256: `cb93a6650a13e1d3418e7046038727d2c2f9faad39d4f295ba0f23a5ebeb0042`
- **Focused edition `v1.10` TeX:**
  - MD5: `8b53cbc9afe219c6b6fb5684ed60e663`
  - SHA-256: `f8d06d90bca7387b3ecdf1489640440e3420447fb83b792236c4bb9819798cdd`
- **Expanded edition `v1.10` PDF (*The asymptotic dual Smale constant equals 1, and other miscellanea*, 33 pp., concept DOI `10.5281/zenodo.24644414`):**
  - MD5: `91e8f8a3741bae47a8ccc3ae3852301d`
  - SHA-256: `56af81ee3c88f93152649305c3daf9c295d8b7b08719ec2a44ef116220eb8987`
- **Expanded edition `v1.10` TeX:**
  - MD5: `cf5c6deb0fd72c25737d20112358dc96`
  - SHA-256: `be2946b7ec25ce53525a99d05c0a40c1c73fe872f2d74bc4c19aee6da4d2083d`

Note on final Zenodo-posted `v1.10` PDFs: the publicly posted editions on Zenodo — Focused (`10.5281/zenodo.24644424`, concept `10.5281/zenodo.24644423`, 26 pp., TeX MD5 `75370698c7dc9e162937d49bc63c8c40`, PDF MD5 `ee5277b34c05799c9da54f564e404c5b`) and Expanded (`10.5281/zenodo.24644415`, concept `10.5281/zenodo.24644414`, 33 pp., TeX MD5 `5b5ec033589305db23c8327e7ef03d9b`, PDF MD5 `b64d15ffab39242022a26e7708c511fc`) — update the pre-star `v1.10` renders listed above only in the Figure 1(a) TikZ green-star color (`starK`) and Panel (a) vertical spacing; all text, theorem statements, proofs, equations, and links are byte-identical, and both still link to paper tag `v1.10`.

## Scope summary

- **48 `PROVED` declarations:** proved in Lean 4 from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero project axioms and zero background hypotheses. This includes unconditional proofs of `thm_1_3_linear_bound` (Theorem 1.3), `prop_2_4_local_mass` (Proposition 2.4), `prop_3_1_lemniscate_scale` (Proposition 3.1), `thm_1_2_asymptotic_constant` (Theorem 1.2 Part 1), and `thm_1_2_rigidity_weak_subsequence` (Theorem 1.2(b) empirical-law concentration along weakly convergent subsequences).
- **3 `PROVED-GIVEN DualSmale.Background.Section2ConformalHeightFact` declarations:** conditional variants `prop_2_4_local_mass_given_conformal`, `thm_1_3_linear_bound_given_conformal`, and `prop_3_1_lemniscate_scale_given_conformal`, each taking `Section2ConformalHeightFact` explicitly as a hypothesis binder. The proposition `Section2ConformalHeightFact` itself is proved unconditionally in [Section2Discharge.lean](DualSmale/Proofs/Section2Discharge.lean) from standard axioms alone.
- **3 `OPEN` declarations (listed in [OPEN_ROWS.txt](OPEN_ROWS.txt)):** `thm_1_1_large_degree` (Theorem 1.1), `thm_1_2_rigidity_full_sequence` (Theorem 1.2(a) and full-sequence variance/centroid), and `prop_5_1_bounded_spread` (asymptotic Proposition 5.1).
- **51 comparator targets:** all 48 unconditionally proved declarations plus the 3 conditional variants are checked in [comparator/](../comparator/README.md) with only `[propext, Classical.choice, Quot.sound]` permitted (`lake comparator` standard, `--paranoid` across all 6 kernels, and `nanoda 0.4.32`).
- **Kernel-replay export:** `leanexport` (`66,400` declaration records across 44 modules, `0` missing) produces SHA-256 `26ae7eea2bcc2ce977377e5c216b9acf33f3389136bc89e75ac6797b65b7e355`.
- **1 `NOT-FORMALIZED` registry entry (`N1`):** retained in `Statements.lean` alongside the three remaining open targets (`thm_1_1_large_degree`, `thm_1_2_rigidity_full_sequence`, `prop_5_1_bounded_spread`), distinguishing supporting analytic machinery proved in compiled modules under `DualSmale/Proofs/` (filled lemniscates, planar multiphase ACF, Schlicht/Koebe bounds, coalescence/tract covering, and Section 6.2 harmonic barriers) from the 51 declarations independently stated and paper-matched in `Statements.lean`.

## Proof methods and differences

1. **Lemma 2.5 (`lemma_2_5_rat_pos`):** Proved algebraically in [RationalPositivity.lean](DualSmale/Proofs/RationalPositivity.lean) by squaring out the radical and reducing to a certified positive degree-17 integer polynomial on `(0, 1)`.
2. **Section 2 conformal-height discharge (`thm_1_3_linear_bound`, `prop_2_4_local_mass`, `prop_3_1_lemniscate_scale`):** Proved unconditionally in [FirstInverseBranch.lean](DualSmale/Proofs/FirstInverseBranch.lean), [BlaschkeSharp.lean](DualSmale/Proofs/BlaschkeSharp.lean), [HomologicalCauchy.lean](DualSmale/Proofs/HomologicalCauchy.lean), [RiemannMappingFull.lean](DualSmale/Proofs/RiemannMappingFull.lean), [ProperBlaschke.lean](DualSmale/Proofs/ProperBlaschke.lean), [MixedGrunsky.lean](DualSmale/Proofs/MixedGrunsky.lean), and [Section2Discharge.lean](DualSmale/Proofs/Section2Discharge.lean).
3. **Lemniscate connectedness (`lemniscate_connected`):** Proved unconditionally in [LemniscateConnected.lean](DualSmale/Proofs/LemniscateConnected.lean) by explicit covering-space path lifting and monodromy conjugation around critical values.
4. **Radial tail bound (`prop_3_2_radial_tail`):** Proved unconditionally in [Section2And3Deep.lean](DualSmale/Proofs/Section2And3Deep.lean) via explicit Lagrange interpolation, Cauchy estimate, and Jensen's formula for polynomials.
5. **Theorem 1.2 Part 1 (`thm_1_2_asymptotic_constant`) and Theorem 1.2(b) weak-subsequence concentration (`thm_1_2_rigidity_weak_subsequence`):** Proved unconditionally in [Theorem1_2Part1.lean](DualSmale/Proofs/Theorem1_2Part1.lean) and [MacroscopicL2AndStep1.lean](DualSmale/Proofs/MacroscopicL2AndStep1.lean) using the compiled weak compactness, Schlicht/Koebe, planar ACF, filled-lemniscate, tract/covering, and coalescence modules.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
