# Audit notes and paper alignment

The [claim map](CLAIM_MAP.tsv) and [audit report](AUDIT.md) track the formal statements in `DualSmale/Paper/Statements.lean` against the `v1.00` paper on the dual Smale mean value conjecture.

## Frozen `v1.00` paper versions

Line references in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) match the frozen `v1.00` focused edition TeX source, whose mathematical Sections 2–6 are byte-identical in the expanded edition TeX source:

- **Focused edition `v1.00` PDF (25 pp., DOI `10.5281/zenodo.24644423`):**
  - MD5: `8a68e9de20e7bf435a9e82741779fb54`
  - SHA-256: `3af3d14116495dfe768e627d207c32abee9ed56ef7b9ad2ffc54b2ac046fa4bd`
- **Focused edition `v1.00` TeX:**
  - MD5: `57480c1539adbbe5829dc99088303fde`
  - SHA-256: `c2fbb54fad15bb07e61576689bb226a276191584a6c135ae061350c842f843c5`
- **Expanded edition `v1.00` PDF (32 pp., DOI `10.5281/zenodo.24644414`):**
  - MD5: `06a6abe9fdb4cc9cc3c419c033f86775`
  - SHA-256: `47e54c05bc59aa0494cf63bbdd92315cecca77fb9fc37558a2e98cf704201ed2`
- **Expanded edition `v1.00` TeX:**
  - MD5: `34996c8506ff56b5fdecc30a4a9a752d`
  - SHA-256: `38568562e51ef94ec7380610e8786196278ec76b2fc0cf1c70de52ba2ce7dd3a`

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
