# Reading guide for DualSmaleLean

This library formalizes results for *The asymptotic dual Smale constant equals 1* (and its expanded companion *The asymptotic dual Smale constant equals 1, and other miscellanea*) on the dual Smale mean value conjecture for complex polynomials of degree `d >= 2`. Core definitions live in [DualSmale/Defs/Basic.lean](DualSmale/Defs/Basic.lean) and [DualSmale/Defs/RatPos.lean](DualSmale/Defs/RatPos.lean); every paper claim is declared in [DualSmale/Paper/Statements.lean](DualSmale/Paper/Statements.lean).

## Results and assumptions

| Paper section / result | Where to read it | Explicit hypotheses |
|---|---|---|
| Section 1: well-definedness, affine/scale invariance, extremal characterization, shifted-power witness (`6` rows) | [AffineAndEquality.lean](DualSmale/Proofs/AffineAndEquality.lean) | Standard axioms alone. |
| Section 2: Lemma 2.5 (`lemma_2_5_rat_pos`) and comparison-map identities (`2` rows) | [RationalPositivity.lean](DualSmale/Proofs/RationalPositivity.lean) | Standard axioms alone. |
| Section 2: height-sum inequality, Proposition 2.4 algebraic assembly, `1 / (25 d)`, layer nestedness, Theorem 1.3 layer-cake assembly (`5` rows) | [LinearAssembly.lean](DualSmale/Proofs/LinearAssembly.lean) · [ConformalAssembly.lean](DualSmale/Proofs/ConformalAssembly.lean) | Standard axioms alone. |
| Section 2: half-disc pseudohyperbolic identity, Lemma 2.3 monotonicity, Blaschke boundary derivative, Schwarz–Pick lower bound (`4` rows) | [Section2Extras.lean](DualSmale/Proofs/Section2Extras.lean) · [Section2And3Deep.lean](DualSmale/Proofs/Section2And3Deep.lean) | Standard axioms alone. |
| Section 2: unconditional Proposition 2.4 (`prop_2_4_local_mass`) and unconditional Theorem 1.3 (`thm_1_3_linear_bound`) (`2` rows) | [Section2Discharge.lean](DualSmale/Proofs/Section2Discharge.lean) · [MixedGrunsky.lean](DualSmale/Proofs/MixedGrunsky.lean) · [RiemannMappingFull.lean](DualSmale/Proofs/RiemannMappingFull.lean) · [FirstInverseBranch.lean](DualSmale/Proofs/FirstInverseBranch.lean) | Standard axioms alone. |
| Section 2: conditional variants (`prop_2_4_local_mass_given_conformal`, `thm_1_3_linear_bound_given_conformal`) (`2` rows) | [ConformalAssembly.lean](DualSmale/Proofs/ConformalAssembly.lean) | `DualSmale.Background.Section2ConformalHeightFact` (discharged in `Section2Discharge.lean`) |
| Section 3: polynomial lemniscate connectedness (`lemniscate_connected`) (`1` row) | [LemniscateConnected.lean](DualSmale/Proofs/LemniscateConnected.lean) | Standard axioms alone. |
| Section 3: Chebyshev minimal deviation, Proposition 3.1 first display, second-display algebraic deduction, unconditional full Proposition 3.1 (`prop_3_1_lemniscate_scale`) (`4` rows) | [Section3Macro.lean](DualSmale/Proofs/Section3Macro.lean) · [MacroAndFinalCore.lean](DualSmale/Proofs/MacroAndFinalCore.lean) · [Section2Discharge.lean](DualSmale/Proofs/Section2Discharge.lean) | Standard axioms alone. |
| Section 3: conditional variant (`prop_3_1_lemniscate_scale_given_conformal`) (`1` row) | [Section3Macro.lean](DualSmale/Proofs/Section3Macro.lean) | `DualSmale.Background.Section2ConformalHeightFact` (discharged in `Section2Discharge.lean`) |
| Section 3: continuum Markov, `arcosh`/Chebyshev bounds, radial tail bound (`prop_3_2_radial_tail`), square-root counting, uniform integrability tail (`5` rows) | [MacroAndFinalCore.lean](DualSmale/Proofs/MacroAndFinalCore.lean) · [Section3Macro.lean](DualSmale/Proofs/Section3Macro.lean) · [Section2And3Deep.lean](DualSmale/Proofs/Section2And3Deep.lean) · [TailAndSection6Assemblies.lean](DualSmale/Proofs/TailAndSection6Assemblies.lean) | Standard axioms alone. |
| Section 4: Lemma 4.1 angular Cauchy–Schwarz, multiphase Dirichlet-energy ODE, two-phase ACF mean-square ODE (`3` rows) | [MultiphaseCore.lean](DualSmale/Proofs/MultiphaseCore.lean) · [MultiphasePlanar.lean](DualSmale/Proofs/MultiphasePlanar.lean) · [PlanarACF.lean](DualSmale/Proofs/PlanarACF.lean) | Standard axioms alone. |
| Section 5: unconditional Theorem 1.2 Part 1 (`thm_1_2_asymptotic_constant`), unconditional Theorem 1.2 Part 2(b) weak-subsequence rigidity (`thm_1_2_rigidity_weak_subsequence`), Proposition 5.1 extremal reciprocal gain, log factor and comparison integral, finite-degree strictness, limit assembly, unit-circle angular rigidity (`7` rows) | [Theorem1_2Part1.lean](DualSmale/Proofs/Theorem1_2Part1.lean) · [MacroscopicL2AndStep1.lean](DualSmale/Proofs/MacroscopicL2AndStep1.lean) · [BoundedSpreadCore.lean](DualSmale/Proofs/BoundedSpreadCore.lean) · [Section5And6Deep.lean](DualSmale/Proofs/Section5And6Deep.lean) | Standard axioms alone. |
| Section 6: Beta integral, harmonic barrier dominance, inner-site counting `Lambda(rho)`, inner real-part gain, Beta-series expansion and bound, barrier slope error vanishing, Proposition 6.1 contradiction assembly, Theorem 1.1 Fourier upper-bound assembly, final two-phase contradiction core (`9` rows; plus compiled Section 6.2 barrier machinery in `Section6Barrier.lean`) | [Section6Cores.lean](DualSmale/Proofs/Section6Cores.lean) · [Section5And6Deep.lean](DualSmale/Proofs/Section5And6Deep.lean) · [TailAndSection6Assemblies.lean](DualSmale/Proofs/TailAndSection6Assemblies.lean) · [MacroAndFinalCore.lean](DualSmale/Proofs/MacroAndFinalCore.lean) · [Section6Barrier.lean](DualSmale/Proofs/Section6Barrier.lean) | Standard axioms alone. |
| Remaining open full-paper targets (`3` open rows: `thm_1_1_large_degree`, `thm_1_2_rigidity_full_sequence`, `prop_5_1_bounded_spread`) | [Statements.lean](DualSmale/Paper/Statements.lean) · [OPEN_ROWS.txt](OPEN_ROWS.txt) | Open (`sorry`); see [OPEN_ROWS.txt](OPEN_ROWS.txt) and [AUDIT.md](AUDIT.md). |

No project axioms are declared anywhere in the library (`scripts/cited_inputs.json` is empty).

## Named background hypothesis

The single named background proposition in [DualSmale/Defs/BackgroundFacts.lean](DualSmale/Defs/BackgroundFacts.lean) is an ordinary Lean `Prop`, never an axiom. Every conditional variant takes it as an explicit argument, and the proposition itself is proved unconditionally in [DualSmale/Proofs/Section2Discharge.lean](DualSmale/Proofs/Section2Discharge.lean) (`DualSmale.Proofs.section2_conformal_height_fact`) from Lean's three standard axioms alone.

| Name | Mathematical content and status |
|---|---|
| `DualSmale.Background.Section2ConformalHeightFact` | Encapsulates the planar potential-theory and conformal-uniformization inputs of Section 2 (Lemma 2.1, Corollary 2.2, Lemma 2.3). Proved unconditionally in `DualSmale.Proofs.Section2Discharge`, yielding unconditional `prop_2_4_local_mass`, `thm_1_3_linear_bound`, and `prop_3_1_lemniscate_scale`. |

## Checking the proof library

The [reader command](README.md#how-to-verify) builds the library, runs the source-policy scan, regenerates [AUDIT.md](AUDIT.md) and [CLAIMS.json](CLAIMS.json) directly from Lean's `#print axioms` and type inspection, and verifies that proof holes occur only in the three listed open rows. The [comparator](../comparator/README.md) checks all 51 proved and conditional declarations in `DualSmale.Paper` against independent open-proof statements using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Its paranoid mode additionally runs Lean's paranoid kernel, lean4lean, nanoda, con-leche, and con-ron. Release verification also includes a full kernel replay of the compiled solution modules.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
