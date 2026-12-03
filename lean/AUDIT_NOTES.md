# Audit notes and paper alignment

The [claim map](CLAIM_MAP.tsv) and [audit report](AUDIT.md) track the formal statements in `DualSmale/Paper/Statements.lean` against the `v1.63` focused edition *The asymptotic dual Smale constant equals 1* and its expanded companion *Expanded Version of "The asymptotic dual Smale constant equals 1"*. The verified Lean code is byte-identical to tags `v1.10` and `v1.11` (registered on Palomar as [`PALOMAR-2026-12-03-000012`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000012&version=1)); `v1.63` updates only the paper-alignment map and audit notes.

## Frozen `v1.63` paper versions

Line references in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) match the frozen `v1.63` focused edition TeX source; mathematical Sections 2–6 (lines 290–1006 of the focused edition TeX and lines 371–1087 of the expanded edition TeX, offset `+81`) are byte-identical across both editions (`94,480` bytes). The additional expanded-edition results (Theorems 1.4–1.6, Sections 7–9) are outside the Lean formalization scope.

- **Focused edition `v1.63` PDF (*The asymptotic dual Smale constant equals 1*, 28 pp., Zenodo [`10.5281/zenodo.24792879`](https://doi.org/10.5281/zenodo.24792879), concept DOI `10.5281/zenodo.24644423`, Hexagon [`2611.01386`](https://hexagonmath.org/2611.01386)):**
  - MD5: `2690e665fb6dab1b8eb9b1f2d2144123`
  - SHA-256: `bbe94266d9751f64303be44a2a43833942224ae1071fee8255440e9ffa9b348f`
- **Focused edition `v1.63` TeX:**
  - MD5: `b91c3a23d80895f525a883ab9ebf47db`
  - SHA-256: `af7a7e04f8c5f6c0ff94aae80c7f079a5409798e16556c4d2c0c7b4f0f976156`
- **Expanded edition `v1.63` PDF (*Expanded Version of "The asymptotic dual Smale constant equals 1"*, 36 pp., Zenodo [`10.5281/zenodo.24792878`](https://doi.org/10.5281/zenodo.24792878), concept DOI `10.5281/zenodo.24644414`, Hexagon [`2611.01385`](https://hexagonmath.org/2611.01385)):**
  - MD5: `67e6f520634458a821be588df5a7710a`
  - SHA-256: `8f4a6de4e9a3c849802b1774b932d63675ab358fe65647e0fbed300f86d2e862`
- **Expanded edition `v1.63` TeX:**
  - MD5: `883607bc99901032873b2e270a862865`
  - SHA-256: `220afa257cd9928f6e00503ef5228f120490b3aad8f9c1891c5e4f5c38bee6ab`

Prior frozen `v1.10` / `v1.11` provenance: the earlier Zenodo `v1.10` renders — Focused (`10.5281/zenodo.24644424`, 26 pp., PDF MD5 `ee5277b34c05799c9da54f564e404c5b`) and Expanded (`10.5281/zenodo.24644415`, 33 pp., PDF MD5 `b64d15ffab39242022a26e7708c511fc`) — remain archived at immutable repository tags `v1.10` and `v1.11` (Palomar Registry `PALOMAR-2026-12-03-000012`).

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
5. **Theorem 1.2 Part 1 (`thm_1_2_asymptotic_constant`) and Theorem 1.2(b) weak-subsequence concentration (`thm_1_2_rigidity_weak_subsequence`):** Proved in [Theorem1_2Part1.lean](DualSmale/Proofs/Theorem1_2Part1.lean) and [MacroscopicL2AndStep1.lean](DualSmale/Proofs/MacroscopicL2AndStep1.lean) from standard axioms alone using the compiled weak compactness, Schlicht/Koebe, planar ACF, filled-lemniscate, tract/covering, and coalescence modules. Note on `thm_1_2_rigidity_weak_subsequence`: the Lean statement takes explicit witness hypotheses `hinv : ∀ d ≥ 2, IsFirstInverseBranch (P d) (f d) 1` and `hsing : ∀ d ≥ 2, IsFirstSingularTarget (P d) (f d) 1 (A d) (c₁ d)` for the maximal unit-disk inverse branch and critical radial endpoint at a boundary singular target (existence of such witnesses for normalized polynomials is proved separately in [FirstInverseBranch.lean](DualSmale/Proofs/FirstInverseBranch.lean) and [Section2Discharge.lean](DualSmale/Proofs/Section2Discharge.lean)).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
