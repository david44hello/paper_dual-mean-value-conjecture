# The asymptotic dual Smale constant equals 1

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_dual-mean-value-conjecture).

Forty-eight formalized claims are proved in Lean 4 from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, including:

- **Theorem 1.3 (`thm_1_3_linear_bound`):** the unconditional all-degree linear lower bound `D(P, a) > 2 / (5 d)` for every `d >= 2`, complex polynomial `P` of degree `d`, and regular point `a` (`P'(a) != 0`), with the Section 2 conformal-height machinery (Lemma 2.1, Corollary 2.2, Lemma 2.3), Proposition 2.4 (`prop_2_4_local_mass`), and both displays of Proposition 3.1 (`prop_3_1_lemniscate_scale`) discharged unconditionally.
- **Theorem 1.2, Part 1 (`thm_1_2_asymptotic_constant`):** the sharp asymptotic constant `lim_{d -> infinity} d * D_min(d) = 1`.
- **Theorem 1.2, Part 2(b) weak-subsequence rigidity (`thm_1_2_rigidity_weak_subsequence`):** along any strictly increasing subsequence with `d * D(P_d) -> 1`, `A_{d_k} -> A` on the unit circle, and weak convergence of the empirical joint law of `(c / d_k, P_{d_k}(c))` to `mu`, `mu` is the point mass `delta_{(u_0, A)}` for some `u_0` on the unit circle.
- Foundational invariance and extremal-equality characterizations, Lemma 2.5, lemniscate connectedness, Proposition 3.2 (continuum Markov, radial tail bound, square-root counting, uniform integrability tail), the multiphase and two-phase ODE bounds of Lemma 4.1, finite-degree bounded-spread perturbation strictness (Proposition 5.1), and the inner-population, counting, Beta-series, harmonic-barrier, Fourier upper-bound, and final two-phase contradiction assemblies of Section 6.

Three legacy conditional variants (`prop_2_4_local_mass_given_conformal`, `thm_1_3_linear_bound_given_conformal`, and `prop_3_1_lemniscate_scale_given_conformal`) are also retained taking the named `Prop` `DualSmale.Background.Section2ConformalHeightFact` as an explicit hypothesis binder (itself proved unconditionally in `DualSmale.Proofs.Section2Discharge`). Three full-paper targets remain open in `DualSmale/Paper/Statements.lean` and are listed in `OPEN_ROWS.txt`: `thm_1_1_large_degree` (Theorem 1.1), `thm_1_2_rigidity_full_sequence` (Theorem 1.2 Part 2 full-sequence convergence with all derivatives, variance, and centroid), and `prop_5_1_bounded_spread` (asymptotic Proposition 5.1).

The [reading guide](WHAT_TO_READ.md) gives the exact assumptions and points to each proof.

## How to verify

Install Git, Python 3, ripgrep (`rg`), and elan. Run the following command from the `lean/` directory.

```sh
./scripts/check.sh --final
```

The command builds the project, checks the source policy, regenerates the axiom and dependency audit, and verifies that proof holes appear only as the three listed open rows. Its last line is

```text
PASS (final): project builds; source policy passes; the only gaps are the listed OPEN rows.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
