# DualSmale claim audit
Generated from Lean output.

NOT-FORMALIZED: 1, OPEN: 3, PROVED: 48, PROVED-GIVEN DualSmale.Background.Section2ConformalHeightFact: 3.

PROVED-GIVEN rows retain named explicit computer checks or background hypotheses, recorded separately below and in CLAIMS.json. Cited axioms remain listed even on conditional rows. CITED is a direct external restatement; PROVED-FROM-CITED is internally derived. OPEN and VIOLATION fail the final check.

Type inspection follows project definition aliases and structure constructor types. Any check occurrence in a signature is conservatively treated as conditional and must occur in a binder type. Semantic equivalence, source fidelity, non-vacuity and completeness still require the independent foundations review.

| # | Lean name | Paper claim | Status | Cited axioms used |
|---|---|---|---|---|
| 1 | `dualSmaleD_attained` | Well-definedness and maximum attainment of `D(P, a)` for `deg P ≥ 2` and `P'(a) ≠ 0`. | PROVED | — |
| 2 | `affine_invariance` | Affine invariance: `Q(z) = (P(a + z) - P(a)) / P'(a)` is normalized and `D(P, a) = D(Q, 0)`. | PROVED | — |
| 3 | `scale_invariance` | Radial scale invariance (first inverse units): `ρ⁻¹ P(ρ z)` preserves normalization and `D(P)`. | PROVED | — |
| 4 | `extremal_form_iff_coincident_critical` | Coincident critical points characterize `P(z) = A (z - c)^d + B` (`A ≠ 0`). | PROVED | — |
| 5 | `extremal_form_dualSmaleD` | Exact equality value: `P(z) = A (z - c)^d + B` (`A ≠ 0`) has `D(P, a) = 1 / d`. | PROVED | — |
| 6 | `shiftedPower_witness_and_Dmin_le` | Shifted-power witness `P(z) = ((1 + z)^d - 1) / d` gives `d * D_min(d) ≤ 1` for all `d ≥ 2`. | PROVED | — |
| 7 | `lemma_2_5_rat_pos` | Lemma 2.5 (`lem:rat-pos`): explicit rational positivity on `(0, 1)`. | PROVED | — |
| 8 | `thm_1_3_comparisonJ_identities` | Algebraic comparison-domain identities inside Proof of Theorem 1.3: boundary sign of `J(z)` on `iℝ` and `\|z + 1/2\| = s`, and `2 J(w) / (s² (1 - h)) = H`. | PROVED | — |
| 9 | `height_sum_of_blaschke_product` | Height-sum algebraic inequality (`eq:height-sum`) used in Proposition 2.4 and Theorem 1.3. | PROVED | — |
| 10 | `prop_2_4_local_mass_of_kernel_and_height` | Proposition 2.4 (`prop:local-mass`) algebraic & height-sum assembly: from nonnegative heights `x` on `V_δ` obeying Corollary 2.2 (`hkernel`) and the Blaschke height-sum lower bound (`hx_sum`), deduce strict `eq:local-mass` via `\|P(c)\| > (1 - δ) \|v\|`. | PROVED | — |
| 11 | `prop_2_4_quarter_constant` | Exact specialization of Proposition 2.4 at `δ = 1/4` yields `1 / (25 d)`. | PROVED | — |
| 12 | `layerDomain_antitone` | Monotonicity of nested layer domains `C_{h₂} ⊆ C_{h₁}` for `0 ≤ h₁ ≤ h₂ < 1`. | PROVED | — |
| 13 | `thm_1_3_layer_cake_assembly` | Theorem 1.3 (`thm:linear`) layer-cake assembly (`eq:layer-bound` and `D(P, 0) > 2 / (5 d)`): from the cumulative mass bound `M(h) > 12/25 (1 - h)` on `(0, 1)`, deduce both `d ∑_{c ∈ C_b} \|P(c)/c\|² > 4/25 (1 - b³)` for every `b ∈ [0, 1)` and `D(P, 0) > 2 / (5 d)`. | PROVED | — |
| 14 | `prop_2_4_local_mass_given_conformal` | Proposition 2.4 (`prop:local-mass`) given the Section 2 conformal-height hypothesis, quantified universally over every first singular target `(v, c₁)`. | PROVED-GIVEN DualSmale.Background.Section2ConformalHeightFact | — |
| 15 | `thm_1_3_linear_bound_given_conformal` | Theorem 1.3 (`thm:linear`) given the Section 2 conformal-height hypothesis: for every `d ≥ 2`, complex polynomial `P` of degree `d`, and regular point `a`, `D(P, a) > 2 / (5 d)`. | PROVED-GIVEN DualSmale.Background.Section2ConformalHeightFact | — |
| 16 | `thm_1_3_halfDiscU_sigma_identity` | Exact pseudohyperbolic distance identity for the half-disc map `U(W) = 1 / W - W / T²` used in the proof of Theorem 1.3. | PROVED | — |
| 17 | `lemma_2_3_blaschke_monotone` | Monotonicity of `p ↦ 2 p / (1 + p²)` on `[0, 1]` used in Lemma 2.3. | PROVED | — |
| 18 | `lemma_2_3_blaschke_boundary_modulus_and_deriv` | Finite Blaschke product unit-circle modulus and boundary derivative sum formula `\|B'(ζ)\| = ∑ (1 - \|a_k\|²) / \|ζ - a_k\|²` on `𝕋` from Lemma 2.3. | PROVED | — |
| 19 | `lemma_2_3_blaschke_schwarz_pick_lower` | Schwarz–Pick lower bound on `g(z) = B(z) / z` in Lemma 2.3: if `g : 𝔻 → 𝔻̄` is holomorphic with `b = \|g(0)\| > 2 r / (1 + r²)` (`0 < r < 1`), then `\|g(z)\| ≥ (b - r) / (1 - b r) > 0` on `{\|z\| ≤ r}` and `\|z g(z)\| > r²` on `{\|z\| = r}`. | PROVED | — |
| 20 | `lemniscate_connected` | Connectedness of polynomial sublevel lemniscates `{\|P\| < T}` for `T > max_{P'(c)=0} \|P(c)\|`, proved unconditionally from standard axioms alone. | PROVED | — |
| 21 | `prop_3_2_continuum_markov` | Proposition 3.2 (`prop:radial-interp`, `eq:cont-markov`): continuum Markov inequality for every complex polynomial `Q` of degree `d` on a compact connected set `K ⊂ ℂ` with `diam K > 0`. | PROVED | — |
| 22 | `prop_3_1_scale_ratio_of_chebyshev_and_Mhalf` | Proposition 3.1 (`prop:lemniscate-scale`) second-display algebraic deduction: from `X ≥ (R G / 4)^n / 2` and `M(1/2) > 6/25` (plus `ρ ≤ D * R`), deduce `1 / (4 K^(25 X²)) ≤ d ρ / R ≤ X` with `K = 4 (2 X)^(1/n)`. | PROVED | — |
| 23 | `prop_3_1_chebyshev_minimal_deviation` | Chebyshev minimal-deviation theorem on `[0, R]` for monic real polynomials of degree `d ≥ 1`. | PROVED | — |
| 24 | `prop_3_1_chebyshev_first_display` | Proposition 3.1 (`prop:lemniscate-scale`) first display `X ≥ (R G / 4)^n / 2` proved unconditionally via Chebyshev projection and `lemniscate_connected`. | PROVED | — |
| 25 | `prop_3_1_lemniscate_scale_given_conformal` | Full Proposition 3.1 (`prop:lemniscate-scale`, both displays of `eq:RG-scale`) given `Section2ConformalHeightFact` (with lemniscate connectedness proved unconditionally). | PROVED-GIVEN DualSmale.Background.Section2ConformalHeightFact | — |
| 26 | `prop_3_2_arcosh_and_chebyshev_bounds` | Elementary `arcosh` and hyperbolic growth inequalities used in Proposition 3.2. | PROVED | — |
| 27 | `prop_3_2_sqrt_counting_of_radial_tail` | Proposition 3.2(a) square-root critical-copy counting bound `#\{j : \|c_j\| ≤ r\} ≤ C √(d r)` deduced from `eq:radial-tail`, Koebe's lower bound `\|c_j\| ≥ 1/4`, and `R ≍ d`. | PROVED | — |
| 28 | `prop_3_2_radial_tail` | Proposition 3.2 (`prop:radial-interp`, `eq:radial-tail`): radial Lagrange interpolation, Cauchy estimate, and Jensen's formula yield the full tail bound unconditionally. | PROVED | — |
| 29 | `prop_3_2_uniform_integrability_tail` | Proposition 3.2(b) uniform integrability tail bound on `n⁻¹ ∑_{y_j ≤ t} (-log y_j)` deduced from `eq:radial-tail`. | PROVED | — |
| 30 | `lemma_4_1_cauchy_schwarz_angles` | Harmonic-mean Cauchy–Schwarz angular bound `k² ≤ ∑ 2π / θ_i` in Lemma 4.1(b). | PROVED | — |
| 31 | `lemma_4_1_multiphase_ode_growth` | Multiphase Dirichlet-energy ODE growth `∏ I_i(r₂) / I_i(r₁) ≥ (r₂ / r₁)^(k²)` in Lemma 4.1(b). | PROVED | — |
| 32 | `lemma_4_1_acf_mean_square_ode` | Two-phase ACF mean-square integral lower bound `m₁(R) + m₂(R) ≥ π R² g₁ g₂` in Lemma 4.1(c). | PROVED | — |
| 33 | `prop_5_1_extremal_reciprocal_gain` | Extremal reciprocal modulus gain `\|α_j\| ≥ 1 + c_M v` in Proposition 5.1. | PROVED | — |
| 34 | `prop_5_1_log_factor_and_exact_J` | Quadratic log factor upper bound `log \|1 - t w\| ≤ -t Re w + t² \|w\|² / 2` and exact comparison integral `∫₀¹ (1 - t β)^(d - 1) dt = (1 - (1 - β)^d) / (d β)` in Proposition 5.1. | PROVED | — |
| 35 | `prop_5_1_finite_degree_strictness` | Full finite-degree Proposition 5.1 (`prop:bounded-spread`) perturbation strictness: for every `M ≥ 1`, there exist `v₀ > 0` and `d₀ ≥ 2` such that every normalized polynomial `P` of degree `d ≥ d₀` whose mean-normalized reciprocal critical points `α_l` satisfy `\|α_l\| ≤ M` and `0 < v = n⁻¹ ∑ \|α_l - 1\|² ≤ v₀` strictly satisfies `d * D(P) > 1`. | PROVED | — |
| 36 | `thm_1_2_asymptotic_constant_of_liminf` | Theorem 1.2 Part 1 assembly: combining the shifted-power upper bound `d * D_min(d) ≤ 1` with `liminf d * D_min(d) ≥ 1` gives `lim_{d → ∞} d * D_min(d) = 1`. | PROVED | — |
| 37 | `thm_1_2_angular_rigidity_unit_circle` | Theorem 1.2(b) Step 1 unit-circle angular rigidity: any normalized positive linear functional on `𝕋` with `\|∫_𝕋 u⁻¹ dσ(u)\| ≥ 1` has `\|∫_𝕋 u⁻¹ dσ(u)\| = 1` and concentrates at a single point `u₀ ∈ 𝕋` (`∫_𝕋 \|u - u₀\|² dσ(u) = 0`). | PROVED | — |
| 38 | `prop_6_1_beta_integral` | Exact Beta integral `∫₀¹ (1 - z)^N z^s dz = s! / ∏_{j=0}^s (N + j + 1)` in Proposition 6.1. | PROVED | — |
| 39 | `lemma_6_5_barrier_dominance` | Harmonic barrier dominance `ρ² Re(1 / (w - 2π i m)) ≥ Re w` on `\|w - 2π i m\| ≤ ρ` in Lemma 6.5(b). | PROVED | — |
| 40 | `lemma_6_2_counting_Lambda_bound` | Logarithmic inner-site counting bound `Λ(ρ) ≤ 2 k + k log(1 + ρ N / (c k²))` in Section 6.2. | PROVED | — |
| 41 | `prop_6_1_inner_real_gain_algebra` | Proposition 6.1 inner-population real-part gain (`eq:inner-real-gain`): combining the small-site logarithmic lower bound with `Re γ_j < 3/4` on nonsmall inner sites. | PROVED | — |
| 42 | `prop_6_1_beta_series_identity_and_bound` | Proposition 6.1 Beta-series expansion of `∫₀¹ (1 - z)^N ∏ (1 - γ_i z) dz` and the elementary symmetric bound `s! \|e_s(γ)\| ≤ (∑ \|γ_i\|)^s`. | PROVED | — |
| 43 | `lemma_6_5_eta_vanishing` | Lemma 6.5(b) barrier slope error vanishing `η_V = o(k / N)`. | PROVED | — |
| 44 | `prop_6_1_full_contradiction_assembly` | Proposition 6.1 full contradiction assembly: combining `eq:inner-real-gain`, `T² ≤ k (V + k / a²)`, and the Beta-series secant lower bound contradicts weak failure `d \|I\| ≤ 1` when `k = o(log(c N r))`. | PROVED | — |
| 45 | `thm_1_1_fourier_upper_bound_assembly` | Theorem 1.1 Section 6.3 Fourier upper-bound assembly: combining `u₁² + u₂² ≤ (R cos ϑ - L)²` with term bounds (i)–(iv) yields `∫₀^{2π} (u₁² + u₂²) dϑ ≤ π R² (1 + (3/2 + C ϱ₁ + ε) k / N)`. | PROVED | — |
| 46 | `thm_1_1_final_contradiction_core` | Final two-phase contradiction core in the proof of Theorem 1.1: comparing `1 + (3/2 + C ϱ₁ + o(1)) k / N` against `(1 - o(k/N)) (N + k + 1)² / (N + 1 + \|v_c\|)²`. | PROVED | — |
| 47 | `thm_1_1_large_degree` | Theorem 1.1 (`thm:large`): Large-degree resolution of the dual Smale mean value conjecture, with both directions of the equality characterization. | OPEN | — |
| 48 | `thm_1_2_asymptotic_constant` | Theorem 1.2 (`thm:asymp`), Part 1: Sharp asymptotic constant `lim_{d → ∞} d * D_min(d) = 1`. | PROVED | — |
| 49 | `thm_1_2_rigidity_full_sequence` | Theorem 1.2 (`thm:asymp`), Part 2 (full-sequence rigidity with all derivatives): along any normalized first-inverse-unit sequence with `d * D(P_d) → 1`, (a) `P_d(z) - A_d (1 - exp(-z / A_d)) → 0` locally uniformly on `ℂ` with all derivatives, and `min_{P_d'(c) = 0} \|c\| → ∞`; (b) along the full sequence, the empirical variance of `c / d` tends to `0` and the modulus of its centroid tends to `1`. | OPEN | — |
| 50 | `thm_1_2_rigidity_weak_subsequence` | Theorem 1.2 (`thm:asymp`), Part 2(b) weak-convergence subsequence rigidity: along any strictly increasing subsequence `d_k` on which `A_{d_k} → A ∈ 𝕋` and the empirical joint law of `(c / d_k, P_{d_k}(c))` converges weakly to a linear functional `μ` (on continuous bounded functions), `μ` is the point mass `δ_{(u₀, A)}` for some `u₀ ∈ 𝕋`. | PROVED | — |
| 51 | `thm_1_3_linear_bound` | Theorem 1.3 (`thm:linear`): Unconditional all-degree linear bound `D(P, a) > 2 / (5 d)` for every `d ≥ 2`, every complex polynomial `P` of degree `d`, and every `a` with `P'(a) ≠ 0`, proved from Lean's three standard axioms alone. | PROVED | — |
| 52 | `prop_2_4_local_mass` | Proposition 2.4 (`prop:local-mass`): Unconditional localized target-disc mass lower bound (and its `δ = 1/4` specialization `> 1 / (25 d)`), proved from Lean's three standard axioms alone. | PROVED | — |
| 53 | `prop_3_1_lemniscate_scale` | Proposition 3.1 (`prop:lemniscate-scale`): Unconditional macroscopic scale control (both displays of `eq:RG-scale`), proved from Lean's three standard axioms alone. | PROVED | — |
| 54 | `prop_5_1_bounded_spread` | Proposition 5.1 (`prop:bounded-spread`): Bounded-spread strictness. | OPEN | — |

## Computer-check propositions and proof status

These are ordinary propositions, never project axioms. Per-entry descriptions distinguish external checks from kernel-proved compatibility interfaces. The public mathematical certificate row records a discharged check; this audit does not execute or certify external programs.

| Lean Prop | Description and external check evidence |
|---|---|

## Named background hypotheses

Explicit hypotheses, never axioms or computer checks. Their source areas are not formalized; conditional deductions retain their exact names. Cited axioms used in a deduction remain listed separately.

| Lean Prop | Scope and review evidence | Status |
|---|---|---|
| `DualSmale.Background.Section2ConformalHeightFact` | NAMED HYPOTHESIS, NOT AN AXIOM. Classical planar potential theory and conformal uniformization for Section 2 (existence of the maximal local inverse branch and a first singular target, mixed Grunsky Dirichlet-area estimate, Green normal-derivative limit via Schwarz reflection, sharp finite Blaschke critical-product bound, Riemann mapping of simply connected preimage components, and Julia's lemma / Schwarz–Pick on the right half-plane). Provides (1) existence of a first inverse branch `(f, ρ)` and first singular target `(v, c₁)` for every normalized polynomial `P` of degree `d ≥ 2`, and (2) for every such `(f, ρ, v, c₁)`, positive half-plane heights `x` and Blaschke-product radii `u` on `V_δ` (`δ ∈ (0, 1)`) and on `C_h` (`h ∈ (0, 1)`) obeying Corollary 2.2, Schwarz–Pick, Julia's lower bound on `X`, and Lemma 2.3's critical-product inequality. All algebraic height-sum deductions, Lemma 2.5 rational positivity, comparison-map identities, nestedness of `C_h`, layer-cake integration, `1 / (25 d)`, and `D(P, a) > 2 / (5 d)` are proved unconditionally in Lean from this hypothesis. | NOT-FORMALIZED |

## NOT-FORMALIZED registry

Every registered omission is counted separately, including background/method entries. An entry is not a proved theorem. Empty registry means no declared omissions, not automatic completeness of the paper inventory.

| # | Kind | Reason and paper location | Status |
|---|---|---|---|
| N1 | library | Remaining open full-paper targets (`thm_1_1_large_degree`, `thm_1_2_rigidity_full_sequence`, `prop_5_1_bounded_spread`) and intermediate Section 3.3--6.2 lemmas not separately declared as paper-matched rows in `Statements.lean`: Section 2 conformal-height machinery (Lemma 2.1, Corollary 2.2, Lemma 2.3), unconditional `prop_2_4_local_mass`, `prop_3_1_lemniscate_scale`, `thm_1_3_linear_bound`, `thm_1_2_asymptotic_constant`, and `thm_1_2_rigidity_weak_subsequence` are proved unconditionally in `Statements.lean`; additional supporting analytic machinery for Sections 3.3--6.2 (filled lemniscates, planar multiphase ACF, Schlicht/Koebe bounds, coalescence/tract covering, and Section 6.2 harmonic barriers) is proved in compiled supporting modules under `DualSmale/Proofs/` but is not independently matched row-by-row to paper statements in `Statements.lean`. | NOT-FORMALIZED |
