/-
DualSmale — formalized statements of the paper.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Defs.RatPos
public import DualSmale.Defs.BackgroundFacts
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.RationalPositivity
public import DualSmale.Proofs.LinearAssembly
public import DualSmale.Proofs.ConformalAssembly
public import DualSmale.Proofs.MacroAndFinalCore
public import DualSmale.Proofs.Section2Extras
public import DualSmale.Proofs.Section3Macro
public import DualSmale.Proofs.MultiphaseCore
public import DualSmale.Proofs.BoundedSpreadCore
public import DualSmale.Proofs.Section6Cores
public import DualSmale.Proofs.Section2And3Deep
public import DualSmale.Proofs.Section5And6Deep
public import DualSmale.Proofs.LemniscateConnected
public import DualSmale.Proofs.TailAndSection6Assemblies
public import DualSmale.Proofs.Section2Discharge
public import DualSmale.Proofs.Theorem1_2Part1
public import DualSmale.Proofs.MacroscopicL2AndStep1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Arcosh

@[expose] public section

noncomputable section

namespace DualSmale.Paper

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

/-! ### Foundational & Running-Text Claims (Section 1) -/

/-- Well-definedness and maximum attainment of `D(P, a)` for `deg P ≥ 2` and `P'(a) ≠ 0`. -/
theorem dualSmaleD_attained (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    (criticalPoints P).Finite ∧
    (criticalPoints P).Nonempty ∧
    (∀ c ∈ criticalPoints P, c ≠ a) ∧
    (∃ c ∈ criticalPoints P, dualSmaleD P a = secantRatio P a c) ∧
    (∀ c ∈ criticalPoints P, secantRatio P a c ≤ dualSmaleD P a) :=
  Proofs.dualSmaleD_attained d hd P hdeg a ha

/-- Affine invariance: `Q(z) = (P(a + z) - P(a)) / P'(a)` is normalized and `D(P, a) = D(Q, 0)`. -/
theorem affine_invariance (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    IsNormalized d (normalizePoly P a) ∧
    dualSmaleD P a = dualSmaleD0 (normalizePoly P a) :=
  Proofs.affine_invariance d hd P hdeg a ha

/-- Radial scale invariance (first inverse units): `ρ⁻¹ P(ρ z)` preserves normalization and `D(P)`. -/
theorem scale_invariance (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P)
    (ρ : ℝ) (hρ : 0 < ρ) :
    IsNormalized d (rescalePoly P ρ) ∧
    dualSmaleD0 (rescalePoly P ρ) = dualSmaleD0 P :=
  Proofs.scale_invariance d hd P hP ρ hρ

/-- Coincident critical points characterize `P(z) = A (z - c)^d + B` (`A ≠ 0`). -/
theorem extremal_form_iff_coincident_critical (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X])
    (hdeg : P.natDegree = d) :
    IsExtremalForm d P ↔ ∃ c : ℂ, ∀ z ∈ criticalPoints P, z = c :=
  Proofs.extremal_form_iff_coincident_critical d hd P hdeg

/-- Exact equality value: `P(z) = A (z - c)^d + B` (`A ≠ 0`) has `D(P, a) = 1 / d`. -/
theorem extremal_form_dualSmaleD (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsExtremalForm d P)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    dualSmaleD P a = 1 / (d : ℝ) :=
  Proofs.extremal_form_dualSmaleD d hd P hP a ha

/-- Shifted-power witness `P(z) = ((1 + z)^d - 1) / d` gives `d * D_min(d) ≤ 1` for all `d ≥ 2`. -/
theorem shiftedPower_witness_and_Dmin_le (d : ℕ) (hd : 2 ≤ d) :
    IsNormalized d (shiftedPower d) ∧
    dualSmaleD0 (shiftedPower d) = 1 / (d : ℝ) ∧
    (d : ℝ) * Dmin d ≤ 1 :=
  Proofs.shiftedPower_witness_and_Dmin_le d hd

/-! ### Section 2: Explicit Rational Positivity, Blaschke Core & Linear Bound -/

/-- Lemma 2.5 (`lem:rat-pos`): explicit rational positivity on `(0, 1)`. -/
theorem lemma_2_5_rat_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ratPosSigma x ∧
    ratPosSigma x < 1 ∧
    1 < ratPosH x ∧
    12 / 25 < ratPosH x * ((1 - Real.sqrt (ratPosSigma x)) / (1 + Real.sqrt (ratPosSigma x))) :=
  Proofs.lemma_2_5_rat_pos x hx0 hx1

/-- Algebraic comparison-domain identities inside Proof of Theorem 1.3:
    boundary sign of `J(z)` on `iℝ` and `|z + 1/2| = s`, and `2 J(w) / (s² (1 - h)) = H`. -/
theorem thm_1_3_comparisonJ_identities (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let h := x ^ 2
    let s := ratPosS x
    let t := ratPosLowerT x
    let w := ratPosW x
    (∀ y : ℝ, (comparisonJ t (Complex.I * (y : ℂ))).re < 0) ∧
    (∀ z : ℂ, ‖z + (1 / 2 : ℂ)‖ = s → 0 ≤ z.re → z.re ≤ t →
      ‖z + (1 / 3 : ℂ)‖ ^ 2 * (comparisonJ t z).re =
        (z.re - t) * ((t - z.re) / 3 + 1 / 9) ∧
      (comparisonJ t z).re ≤ 0) ∧
    2 * comparisonJReal t w / (s ^ 2 * (1 - h)) = ratPosH x :=
  Proofs.thm_1_3_comparisonJ_identities x hx0 hx1

/-- Height-sum algebraic inequality (`eq:height-sum`) used in Proposition 2.4 and Theorem 1.3. -/
theorem height_sum_of_blaschke_product {ι : Type*} (S : Finset ι)
    (u x : ι → ℝ) (X σ : ℝ)
    (hX : 0 < X) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hx : ∀ j ∈ S, 0 < x j)
    (hu_nonneg : ∀ j ∈ S, 0 ≤ u j)
    (hsp : ∀ j ∈ S, |X - x j| / (X + x j) ≤ u j)
    (hprod : (∏ j ∈ S, u j) ≤ Real.sqrt σ) :
    X * ((1 - Real.sqrt σ) / (1 + Real.sqrt σ)) ≤ ∑ j ∈ S, x j :=
  Proofs.height_sum_of_blaschke_product S u x X σ hX hσ0 hσ1 hx hu_nonneg hsp hprod

/-- Proposition 2.4 (`prop:local-mass`) algebraic & height-sum assembly:
    from nonnegative heights `x` on `V_δ` obeying Corollary 2.2 (`hkernel`) and the Blaschke
    height-sum lower bound (`hx_sum`), deduce strict `eq:local-mass` via `|P(c)| > (1 - δ) |v|`. -/
theorem prop_2_4_local_mass_of_kernel_and_height (d : ℕ) (hd : 2 ≤ d)
    (P : ℂ[X]) (hP : IsNormalized d P) (v c₁ : ℂ) (hv : 0 < ‖v‖)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (x : ℂ → ℝ)
    (hx_nonneg : ∀ c ∈ localMassDomain P v c₁ δ, 0 ≤ x c)
    (hkernel :
      let s := (1 + δ) / 2
      ∀ c ∈ criticalCopies P, c ∈ localMassDomain P v c₁ δ →
        (2 * x c / (d : ℝ)) * (‖P.eval c‖ / (s * ‖v‖)) ^ 2 ≤ ‖P.eval c / c‖ ^ 2)
    (hx_sum :
      let s := (1 + δ) / 2
      s * δ / (3 * (4 - δ)) ≤
        (((criticalCopies P).filter (fun c => c ∈ localMassDomain P v c₁ δ)).map x).sum) :
    4 * δ * (1 - δ) ^ 2 / (3 * (1 + δ) * (4 - δ) * (d : ℝ)) < localMassSum P v c₁ δ :=
  Proofs.prop_2_4_local_mass_of_kernel_and_height d hd P hP v c₁ hv δ hδ0 hδ1 x hx_nonneg hkernel hx_sum

/-- Exact specialization of Proposition 2.4 at `δ = 1/4` yields `1 / (25 d)`. -/
theorem prop_2_4_quarter_constant (d : ℕ) :
    4 * (1 / 4 : ℝ) * (1 - 1 / 4) ^ 2 / (3 * (1 + 1 / 4) * (4 - 1 / 4) * (d : ℝ)) =
      1 / (25 * (d : ℝ)) :=
  Proofs.prop_2_4_quarter_constant d

/-- Monotonicity of nested layer domains `C_{h₂} ⊆ C_{h₁}` for `0 ≤ h₁ ≤ h₂ < 1`. -/
theorem layerDomain_antitone (P : ℂ[X]) (v c₁ : ℂ)
    {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₁₂ : h₁ ≤ h₂) (hh₂ : h₂ < 1) :
    layerDomain P v c₁ h₂ ⊆ layerDomain P v c₁ h₁ :=
  Proofs.layerDomain_antitone P v c₁ hh₁ hh₁₂ hh₂

/-- Theorem 1.3 (`thm:linear`) layer-cake assembly (`eq:layer-bound` and `D(P, 0) > 2 / (5 d)`):
    from the cumulative mass bound `M(h) > 12/25 (1 - h)` on `(0, 1)`, deduce both
    `d ∑_{c ∈ C_b} |P(c)/c|² > 4/25 (1 - b³)` for every `b ∈ [0, 1)` and `D(P, 0) > 2 / (5 d)`. -/
theorem thm_1_3_layer_cake_assembly (d : ℕ) (hd : 2 ≤ d)
    (P : ℂ[X]) (hP : IsNormalized d P) (v c₁ : ℂ) (hv : 0 < ‖v‖)
    (hM : ∀ h : ℝ, 0 < h → h < 1 → 12 / 25 * (1 - h) < layerMassM P v c₁ h) :
    (∀ b : ℝ, 0 ≤ b → b < 1 → 4 / 25 * (1 - b ^ 3) < layerSecantSum P v c₁ b) ∧
    2 / (5 * (d : ℝ)) < dualSmaleD0 P :=
  Proofs.thm_1_3_layer_cake_assembly d hd P hP v c₁ hv hM

/-- Proposition 2.4 (`prop:local-mass`) given the Section 2 conformal-height hypothesis,
    quantified universally over every first singular target `(v, c₁)`. -/
theorem prop_2_4_local_mass_given_conformal
    (hConf : DualSmale.Background.Section2ConformalHeightFact)
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P)
    (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ)
    (hinv : IsFirstInverseBranch P f ρ)
    (hsing : IsFirstSingularTarget P f ρ v c₁) :
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      4 * δ * (1 - δ) ^ 2 / (3 * (1 + δ) * (4 - δ) * (d : ℝ)) < localMassSum P v c₁ δ) ∧
    1 / (25 * (d : ℝ)) < localMassSum P v c₁ (1 / 4) :=
  Proofs.prop_2_4_local_mass_given_conformal hConf d hd P hP f ρ v c₁ hinv hsing

/-- Theorem 1.3 (`thm:linear`) given the Section 2 conformal-height hypothesis:
    for every `d ≥ 2`, complex polynomial `P` of degree `d`, and regular point `a`,
    `D(P, a) > 2 / (5 d)`. -/
theorem thm_1_3_linear_bound_given_conformal
    (hConf : DualSmale.Background.Section2ConformalHeightFact)
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    2 / (5 * (d : ℝ)) < dualSmaleD P a :=
  Proofs.thm_1_3_linear_bound_given_conformal hConf d hd P hdeg a ha

/-- Exact pseudohyperbolic distance identity for the half-disc map `U(W) = 1 / W - W / T²`
    used in the proof of Theorem 1.3. -/
theorem thm_1_3_halfDiscU_sigma_identity (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let t := ratPosLowerT x
    let T := ratPosUpperT x
    let w := ratPosW x
    let Ut := (halfDiscU T (t : ℂ)).re
    let Uw := (halfDiscU T (w : ℂ)).re
    0 < Uw ∧ Uw < Ut ∧ (Ut - Uw) / (Ut + Uw) = ratPosSigma x :=
  Proofs.thm_1_3_halfDiscU_sigma_identity x hx0 hx1

/-- Monotonicity of `p ↦ 2 p / (1 + p²)` on `[0, 1]` used in Lemma 2.3. -/
theorem lemma_2_3_blaschke_monotone {p r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hle : 2 * p / (1 + p ^ 2) ≤ 2 * r / (1 + r ^ 2)) :
    p ≤ r :=
  Proofs.lemma_2_3_blaschke_monotone hp0 hp1 hr0 hr1 hle

/-- Finite Blaschke product unit-circle modulus and boundary derivative sum formula
    `|B'(ζ)| = ∑ (1 - |a_k|²) / |ζ - a_k|²` on `𝕋` from Lemma 2.3. -/
theorem lemma_2_3_blaschke_boundary_modulus_and_deriv {ι : Type*} (S : Finset ι)
    (lam : ℂ) (hlam : ‖lam‖ = 1) (a : ι → ℂ) (ha : ∀ k ∈ S, ‖a k‖ < 1)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    let B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
    ‖B ζ‖ = 1 ∧ ‖deriv B ζ‖ = ∑ k ∈ S, (1 - ‖a k‖ ^ 2) / ‖ζ - a k‖ ^ 2 :=
  Proofs.lemma_2_3_blaschke_boundary_modulus_and_deriv S lam hlam a ha ζ hζ

/-- Schwarz–Pick lower bound on `g(z) = B(z) / z` in Lemma 2.3:
    if `g : 𝔻 → 𝔻̄` is holomorphic with `b = |g(0)| > 2 r / (1 + r²)` (`0 < r < 1`),
    then `|g(z)| ≥ (b - r) / (1 - b r) > 0` on `{|z| ≤ r}` and `|z g(z)| > r²` on `{|z| = r}`. -/
theorem lemma_2_3_blaschke_schwarz_pick_lower (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_maps : MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1))
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hb : 2 * r / (1 + r ^ 2) < ‖g 0‖) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) r, (‖g 0‖ - r) / (1 - ‖g 0‖ * r) ≤ ‖g z‖ ∧ g z ≠ 0) ∧
    (∀ z ∈ Metric.sphere (0 : ℂ) r, r ^ 2 < ‖z * g z‖) :=
  Proofs.lemma_2_3_blaschke_schwarz_pick_lower g hg_diff hg_maps r hr0 hr1 hb

/-! ### Section 3: Macroscopic Geometry, Chebyshev & Continuum Markov -/

/-- Connectedness of polynomial sublevel lemniscates `{|P| < T}` for `T > max_{P'(c)=0} |P(c)|`,
    proved unconditionally from standard axioms alone. -/
theorem lemniscate_connected (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (T : ℝ) (hT : maxCritValue P < T) :
    IsConnected {z : ℂ | ‖P.eval z‖ < T} :=
  Proofs.lemniscate_connected d hd P hdeg T hT

/-- Proposition 3.2 (`prop:radial-interp`, `eq:cont-markov`):
    continuum Markov inequality for every complex polynomial `Q` of degree `d` on a compact
    connected set `K ⊂ ℂ` with `diam K > 0`. -/
theorem prop_3_2_continuum_markov (d : ℕ) (hd : 1 ≤ d) (Q : ℂ[X]) (hdeg : Q.natDegree ≤ d)
    (K : Set ℂ) (hKc : IsCompact K) (hKconn : IsConnected K)
    (hKdiam : 0 < Metric.diam K) :
    ∀ x ∈ K, ‖Q.derivative.eval x‖ ≤
      (2 * Real.cosh 2 * (d : ℝ) ^ 2 / Metric.diam K) * sSup ((fun z : ℂ => ‖Q.eval z‖) '' K) :=
  Proofs.prop_3_2_continuum_markov d hd Q hdeg K hKc hKconn hKdiam

/-- Proposition 3.1 (`prop:lemniscate-scale`) second-display algebraic deduction:
    from `X ≥ (R G / 4)^n / 2` and `M(1/2) > 6/25` (plus `ρ ≤ D * R`), deduce
    `1 / (4 K^(25 X²)) ≤ d ρ / R ≤ X` with `K = 4 (2 X)^(1/n)`. -/
theorem prop_3_1_scale_ratio_of_chebyshev_and_Mhalf (d : ℕ) (hd : 2 ≤ d)
    (P : ℂ[X]) (hP : IsNormalized d P) (v c₁ : ℂ) (hv : 0 < ‖v‖)
    (hMhalf : 6 / 25 < layerMassM P v c₁ (1 / 2))
    (hCheb : (d : ℝ) * dualSmaleD0 P ≥ ((maxCritRadius P * critGeomMean P) / 4) ^ (d - 1) / 2)
    (hFirst : ‖v‖ ≤ dualSmaleD0 P * maxCritRadius P) :
    let X := (d : ℝ) * dualSmaleD0 P
    let K := 4 * (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ))
    1 / (4 * K ^ (25 * X ^ 2)) ≤ (d : ℝ) * ‖v‖ / maxCritRadius P ∧
    (d : ℝ) * ‖v‖ / maxCritRadius P ≤ X :=
  Proofs.prop_3_1_scale_ratio_of_chebyshev_and_Mhalf d hd P hP v c₁ hv hMhalf hCheb hFirst

/-- Chebyshev minimal-deviation theorem on `[0, R]` for monic real polynomials of degree `d ≥ 1`. -/
theorem prop_3_1_chebyshev_minimal_deviation (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (Q : ℝ[X]) (hmonic : Q.Monic) (hdeg : Q.natDegree = d) :
    ∃ x ∈ Set.Icc 0 R, 2 * (R / 4) ^ d ≤ |Q.eval x| :=
  Proofs.prop_3_1_chebyshev_minimal_deviation d hd R hR Q hmonic hdeg

/-- Proposition 3.1 (`prop:lemniscate-scale`) first display `X ≥ (R G / 4)^n / 2`
    proved unconditionally via Chebyshev projection and `lemniscate_connected`. -/
theorem prop_3_1_chebyshev_first_display
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P) :
    ((maxCritRadius P * critGeomMean P) / 4) ^ (d - 1) / 2 ≤ (d : ℝ) * dualSmaleD0 P :=
  Proofs.prop_3_1_chebyshev_first_display d hd P hP

/-- Full Proposition 3.1 (`prop:lemniscate-scale`, both displays of `eq:RG-scale`)
    given `Section2ConformalHeightFact` (with lemniscate connectedness proved unconditionally). -/
theorem prop_3_1_lemniscate_scale_given_conformal
    (hConf : DualSmale.Background.Section2ConformalHeightFact)
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P) :
    ∃ (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ),
      IsFirstInverseBranch P f ρ ∧
      IsFirstSingularTarget P f ρ v c₁ ∧
      let X := (d : ℝ) * dualSmaleD0 P
      let K := 4 * (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ))
      ((maxCritRadius P * critGeomMean P) / 4) ^ (d - 1) / 2 ≤ X ∧
      1 / (4 * K ^ (25 * X ^ 2)) ≤ (d : ℝ) * ρ / maxCritRadius P ∧
      (d : ℝ) * ρ / maxCritRadius P ≤ X :=
  Proofs.prop_3_1_lemniscate_scale_given_conformal hConf d hd P hP

/-- Elementary `arcosh` and hyperbolic growth inequalities used in Proposition 3.2. -/
theorem prop_3_2_arcosh_and_chebyshev_bounds :
    (∀ s : ℝ, 0 ≤ s → Real.arcosh (1 + 4 * s) ≤ Real.sqrt (8 * s)) ∧
    (∀ d : ℕ, 1 ≤ d → Real.arcosh (1 + 2 / (d : ℝ) ^ 2) ≤ 2 / (d : ℝ)) ∧
    (∀ (d : ℕ) (x : ℝ), 1 ≤ x → Real.cosh ((d : ℝ) * Real.arcosh x) ≤ Real.exp ((d : ℝ) * Real.arcosh x)) :=
  Proofs.prop_3_2_arcosh_and_chebyshev_bounds

/-- Proposition 3.2(a) square-root critical-copy counting bound `#\{j : |c_j| ≤ r\} ≤ C √(d r)`
    deduced from `eq:radial-tail`, Koebe's lower bound `|c_j| ≥ 1/4`, and `R ≍ d`. -/
theorem prop_3_2_sqrt_counting_of_radial_tail (X c₁ c₂ : ℝ)
    (hX : 0 < X) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (P : ℂ[X]), IsNormalized d P →
        c₁ * (d : ℝ) ≤ maxCritRadius P → maxCritRadius P ≤ c₂ * (d : ℝ) →
        (∀ c ∈ criticalCopies P, (1 / 4 : ℝ) ≤ ‖c‖) →
        (∀ s : ℝ, 0 < s →
          ((criticalCopies P).map (fun c => logPos (s / (‖c‖ / maxCritRadius P)))).sum ≤
            Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.sqrt (8 * s)) →
        ∀ r : ℝ, 0 < r →
          (((criticalCopies P).filter (fun c => ‖c‖ ≤ r)).card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * r) :=
  Proofs.prop_3_2_sqrt_counting_of_radial_tail X c₁ c₂ hX hc₁ hc₂

/-- Proposition 3.2 (`prop:radial-interp`, `eq:radial-tail`): radial Lagrange interpolation,
    Cauchy estimate, and Jensen's formula yield the full tail bound unconditionally. -/
theorem prop_3_2_radial_tail
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P)
    (s : ℝ) (hs : 0 < s) :
    let R := maxCritRadius P
    let X := (d : ℝ) * dualSmaleD0 P
    ((criticalCopies P).map (fun c => logPos (s / (‖c‖ / R)))).sum ≤
      Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.arcosh (1 + 4 * s) ∧
    Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.arcosh (1 + 4 * s) ≤
      Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.sqrt (8 * s) :=
  Proofs.prop_3_2_radial_tail d hd P hP s hs

/-- Proposition 3.2(b) uniform integrability tail bound on `n⁻¹ ∑_{y_j ≤ t} (-log y_j)`
    deduced from `eq:radial-tail`. -/
theorem prop_3_2_uniform_integrability_tail (d : ℕ) (hd : 2 ≤ d)
    (P : ℂ[X]) (hP : IsNormalized d P) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hTail : ∀ s : ℝ, 0 < s →
      let R := maxCritRadius P
      let X := (d : ℝ) * dualSmaleD0 P
      ((criticalCopies P).map (fun c => logPos (s / (‖c‖ / R)))).sum ≤
        Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.sqrt (8 * s)) :
    let R := maxCritRadius P
    let X := (d : ℝ) * dualSmaleD0 P
    let n : ℝ := ((d - 1 : ℕ) : ℝ)
    n⁻¹ * (((criticalCopies P).filter (fun c => ‖c‖ / R ≤ t)).map
      (fun c => -Real.log (‖c‖ / R))).sum ≤
      n⁻¹ * (Real.log (X / ((d : ℝ) * t)) + (d : ℝ) * Real.sqrt (8 * t)) +
      (Real.log (1 / t) / Real.log 2) *
        (n⁻¹ * (Real.log (X / ((d : ℝ) * (2 * t))) + (d : ℝ) * Real.sqrt (16 * t))) :=
  Proofs.prop_3_2_uniform_integrability_tail d hd P hP t ht0 ht1 hTail

/-! ### Section 4: Multiphase Monotonicity Core (Lemma 4.1) -/

/-- Harmonic-mean Cauchy–Schwarz angular bound `k² ≤ ∑ 2π / θ_i` in Lemma 4.1(b). -/
theorem lemma_4_1_cauchy_schwarz_angles (k : ℕ) (hk : 2 ≤ k) (θ : Fin k → ℝ)
    (hθ_pos : ∀ i, 0 < θ i) (hθ_sum : (∑ i, θ i) ≤ 2 * Real.pi) :
    (k : ℝ) ^ 2 ≤ ∑ i, (2 * Real.pi / θ i) :=
  Proofs.lemma_4_1_cauchy_schwarz_angles k hk θ hθ_pos hθ_sum

/-- Multiphase Dirichlet-energy ODE growth `∏ I_i(r₂) / I_i(r₁) ≥ (r₂ / r₁)^(k²)` in Lemma 4.1(b). -/
theorem lemma_4_1_multiphase_ode_growth (k : ℕ) (hk : 2 ≤ k) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (I I' θ : Fin k → ℝ → ℝ)
    (hI_pos : ∀ i r, r ∈ Set.Icc r₁ r₂ → 0 < I i r)
    (hI_deriv : ∀ i r, r ∈ Set.Icc r₁ r₂ → HasDerivAt (I i) (I' i r) r)
    (hθ_pos : ∀ i r, r ∈ Set.Icc r₁ r₂ → 0 < θ i r)
    (hθ_sum : ∀ r, r ∈ Set.Icc r₁ r₂ → (∑ i, θ i r) ≤ 2 * Real.pi)
    (hode : ∀ i r, r ∈ Set.Icc r₁ r₂ → 2 * Real.pi / θ i r ≤ r * I' i r / I i r) :
    (r₂ / r₁) ^ (k ^ 2) ≤ ∏ i : Fin k, (I i r₂ / I i r₁) :=
  Proofs.lemma_4_1_multiphase_ode_growth k hk hr₁ hr₁₂ I I' θ hI_pos hI_deriv hθ_pos hθ_sum hode

/-- Two-phase ACF mean-square integral lower bound `m₁(R) + m₂(R) ≥ π R² g₁ g₂` in Lemma 4.1(c). -/
theorem lemma_4_1_acf_mean_square_ode {R g₁ g₂ : ℝ}
    (hR : 0 < R) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (m₁ m₂ m' I₁ I₂ : ℝ → ℝ)
    (hm_cont : ContinuousOn (fun r => m₁ r + m₂ r) (Set.Icc 0 R))
    (hm0 : m₁ 0 + m₂ 0 = 0)
    (hm_deriv : ∀ r ∈ Set.Ioo 0 R, HasDerivAt (fun t => m₁ t + m₂ t) (m' r) r)
    (hI₁ : ∀ r ∈ Set.Ioo 0 R, 0 ≤ I₁ r)
    (hI₂ : ∀ r ∈ Set.Ioo 0 R, 0 ≤ I₂ r)
    (hflux : ∀ r ∈ Set.Ioo 0 R, I₁ r + I₂ r ≤ (r / 2) * m' r)
    (hmono : ∀ r ∈ Set.Ioo 0 R, (Real.pi / 2) ^ 2 * g₁ ^ 2 * g₂ ^ 2 * r ^ 4 ≤ I₁ r * I₂ r) :
    Real.pi * R ^ 2 * g₁ * g₂ ≤ m₁ R + m₂ R :=
  Proofs.lemma_4_1_acf_mean_square_ode hR hg₁ hg₂ m₁ m₂ m' I₁ I₂ hm_cont hm0 hm_deriv hI₁ hI₂ hflux hmono

/-! ### Section 5: Bounded-Spread Strictness Core (Proposition 5.1) -/

/-- Extremal reciprocal modulus gain `|α_j| ≥ 1 + c_M v` in Proposition 5.1. -/
theorem prop_5_1_extremal_reciprocal_gain {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 1 ≤ M)
    (α : Fin n → ℂ)
    (hmean : ((n : ℂ)⁻¹) * ∑ l : Fin n, α l = 1)
    (hbound : ∀ l, ‖α l‖ ≤ M) :
    let v : ℝ := ((n : ℝ)⁻¹) * ∑ l : Fin n, ‖α l - 1‖ ^ 2
    ∃ j : Fin n, (3 / 4 : ℝ) ≤ (α j).re ∧
      1 + v / (4 * (M + 1) ^ 2 + M + 2) ≤ ‖α j‖ :=
  Proofs.prop_5_1_extremal_reciprocal_gain hn hM α hmean hbound

/-- Quadratic log factor upper bound `log |1 - t w| ≤ -t Re w + t² |w|² / 2` and exact
    comparison integral `∫₀¹ (1 - t β)^(d - 1) dt = (1 - (1 - β)^d) / (d β)` in Proposition 5.1. -/
theorem prop_5_1_log_factor_and_exact_J :
    (∀ (t : ℝ) (w : ℂ), 1 - (t : ℂ) * w ≠ 0 →
      Real.log ‖1 - (t : ℂ) * w‖ ≤ -t * w.re + t ^ 2 * ‖w‖ ^ 2 / 2) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (β : ℂ), β ≠ 0 →
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * β) ^ (d - 1)) = (1 - (1 - β) ^ d) / ((d : ℂ) * β)) :=
  Proofs.prop_5_1_log_factor_and_exact_J

/-- Full finite-degree Proposition 5.1 (`prop:bounded-spread`) perturbation strictness:
    for every `M ≥ 1`, there exist `v₀ > 0` and `d₀ ≥ 2` such that every normalized polynomial `P`
    of degree `d ≥ d₀` whose mean-normalized reciprocal critical points `α_l` satisfy `|α_l| ≤ M`
    and `0 < v = n⁻¹ ∑ |α_l - 1|² ≤ v₀` strictly satisfies `d * D(P) > 1`. -/
theorem prop_5_1_finite_degree_strictness (M : ℝ) (hM : 1 ≤ M) :
    ∃ (v₀ : ℝ) (d₀ : ℕ), 0 < v₀ ∧ 2 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d → ∀ (P : ℂ[X]), IsNormalized d P →
        ∀ (c : Fin (d - 1) → ℂ),
          ((List.ofFn c : List ℂ) : Multiset ℂ) = criticalCopies P →
          let μ₁ : ℂ := (((d - 1 : ℕ) : ℂ)⁻¹) * ∑ l : Fin (d - 1), (c l)⁻¹
          μ₁ ≠ 0 →
          let α : Fin (d - 1) → ℂ := fun l => (c l)⁻¹ / μ₁
          let v : ℝ := (((d - 1 : ℕ) : ℝ)⁻¹) * ∑ l : Fin (d - 1), ‖α l - 1‖ ^ 2
          (∀ l, ‖α l‖ ≤ M) → 0 < v → v ≤ v₀ →
          1 < (d : ℝ) * dualSmaleD0 P :=
  Proofs.prop_5_1_finite_degree_strictness M hM

/-- Theorem 1.2 Part 1 assembly: combining the shifted-power upper bound `d * D_min(d) ≤ 1`
    with `liminf d * D_min(d) ≥ 1` gives `lim_{d → ∞} d * D_min(d) = 1`. -/
theorem thm_1_2_asymptotic_constant_of_liminf
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, 1 - ε ≤ (d : ℝ) * Dmin d) :
    Tendsto (fun d : ℕ => (d : ℝ) * Dmin d) atTop (𝓝 1) :=
  Proofs.thm_1_2_asymptotic_constant_of_liminf hlower

/-- Theorem 1.2(b) Step 1 unit-circle angular rigidity: any normalized positive linear functional
    on `𝕋` with `|∫_𝕋 u⁻¹ dσ(u)| ≥ 1` has `|∫_𝕋 u⁻¹ dσ(u)| = 1` and concentrates at a single
    point `u₀ ∈ 𝕋` (`∫_𝕋 |u - u₀|² dσ(u) = 0`). -/
theorem thm_1_2_angular_rigidity_unit_circle
    (Λ : (ℂ → ℝ) → ℝ)
    (hadd : ∀ f g, Λ (fun u => f u + g u) = Λ f + Λ g)
    (hsmul : ∀ (r : ℝ) f, Λ (fun u => r * f u) = r * Λ f)
    (hmono : ∀ f, (∀ u : ℂ, ‖u‖ = 1 → 0 ≤ f u) → 0 ≤ Λ f)
    (hone : Λ (fun _ => 1) = 1)
    (hge : 1 ≤ ‖(⟨Λ (fun u => (u⁻¹).re), Λ (fun u => (u⁻¹).im)⟩ : ℂ)‖) :
    ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧ Λ (fun u => ‖u - u₀‖ ^ 2) = 0 :=
  Proofs.thm_1_2_angular_rigidity_unit_circle Λ hadd hsmul hmono hone hge

/-! ### Section 6: Inner Population, Counting, Harmonic Barrier & Final Contradiction -/

/-- Exact Beta integral `∫₀¹ (1 - z)^N z^s dz = s! / ∏_{j=0}^s (N + j + 1)` in Proposition 6.1. -/
theorem prop_6_1_beta_integral (N s : ℕ) :
    (∫ z in (0 : ℝ)..1, (1 - z) ^ N * z ^ s) =
      (s.factorial : ℝ) / (∏ j ∈ Finset.range (s + 1), ((N + j + 1 : ℕ) : ℝ)) :=
  Proofs.prop_6_1_beta_integral N s

/-- Harmonic barrier dominance `ρ² Re(1 / (w - 2π i m)) ≥ Re w` on `|w - 2π i m| ≤ ρ` in Lemma 6.5(b). -/
theorem lemma_6_5_barrier_dominance (w : ℂ) (m : ℤ) (ρ : ℝ)
    (hg : 0 < w.re)
    (hne : w - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I ≠ 0)
    (hdist : ‖w - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ ρ) :
    w.re ≤ ρ ^ 2 * (1 / (w - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re :=
  Proofs.lemma_6_5_barrier_dominance w m ρ hg hne hdist

/-- Logarithmic inner-site counting bound `Λ(ρ) ≤ 2 k + k log(1 + ρ N / (c k²))` in Section 6.2. -/
theorem lemma_6_2_counting_Lambda_bound (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (c ρ : ℝ) (hc : 0 < c) (hρ : 0 < ρ)
    (x : Fin k → ℝ) (hx_pos : ∀ j, 0 < x j)
    (hx_lower : ∀ j : Fin k, c * ((j.1 + 1 : ℝ) ^ 2) / (N : ℝ) ≤ (N : ℝ) * x j) :
    (∑ j : Fin k, Real.log (1 + ρ / ((N : ℝ) * x j))) ≤
      (k : ℝ) * (2 + Real.log (1 + ρ * (N : ℝ) / (c * (k : ℝ) ^ 2))) :=
  Proofs.lemma_6_2_counting_Lambda_bound k N hk hN c ρ hc hρ x hx_pos hx_lower

/-- Proposition 6.1 inner-population real-part gain (`eq:inner-real-gain`):
    combining the small-site logarithmic lower bound with `Re γ_j < 3/4` on nonsmall inner sites. -/
theorem prop_6_1_inner_real_gain_algebra (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (a c r v : ℝ) (ha : 0 < a) (hc : 0 < c) (hr : 0 < r) (hv : v ≤ 1 / 2)
    (x : Fin k → ℂ) (hx_r : ∀ i, r ≤ ‖x i‖)
    (small : Finset (Fin k))
    (hsmall_le : ∀ i ∈ small, ‖x i‖ ≤ a)
    (hnonsmall_gt : ∀ j ∉ small, a < ‖x j‖)
    (hsmall_log : ∀ i ∈ small,
      Real.log (c * (N : ℝ) * ‖x i‖) -
        ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤
        (N : ℝ) * ‖x i‖ ^ 2 * ((1 + v) / 2 - (x i)⁻¹.re))
    (hnonsmall_re : ∀ j ∉ small, (x j)⁻¹.re < 3 / 4) :
    let V : ℝ := ∑ i ∈ small, ‖(x i)⁻¹‖ ^ 2
    (k : ℝ) / 4 + (V / (N : ℝ)) * (Real.log (c * (N : ℝ) * r) - (k : ℝ)) ≤
      (k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re :=
  Proofs.prop_6_1_inner_real_gain_algebra k N hk hN a c r v ha hc hr hv x hx_r small
    hsmall_le hnonsmall_gt hsmall_log hnonsmall_re

/-- Proposition 6.1 Beta-series expansion of `∫₀¹ (1 - z)^N ∏ (1 - γ_i z) dz` and the
    elementary symmetric bound `s! |e_s(γ)| ≤ (∑ |γ_i|)^s`. -/
theorem prop_6_1_beta_series_identity_and_bound (N k : ℕ) (γ : Fin k → ℂ) :
    let e : ℕ → ℂ := fun s =>
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s, ∏ i ∈ S, γ i
    let T : ℝ := ∑ i : Fin k, ‖γ i‖
    (∫ z in (0 : ℝ)..1, (((1 - z : ℝ) : ℂ) ^ N) * ∏ i : Fin k, (1 - γ i * (z : ℂ))) =
      ∑ s ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ s * e s *
          ((s.factorial : ℂ) / ∏ j ∈ Finset.range (s + 1), ((N + j + 1 : ℕ) : ℂ)) ∧
    ∀ s ≤ k, (s.factorial : ℝ) * ‖e s‖ ≤ T ^ s :=
  Proofs.prop_6_1_beta_series_identity_and_bound N k γ

/-- Lemma 6.5(b) barrier slope error vanishing `η_V = o(k / N)`. -/
theorem lemma_6_5_eta_vanishing
    (N k : ℕ → ℕ) (S L : ℕ → ℝ) (C₁ C₂ : ℝ)
    (hN_pos : ∀ᶠ m in atTop, 0 < N m)
    (hk_inf : Tendsto (fun m => (k m : ℝ)) atTop atTop)
    (hS_inf : Tendsto S atTop atTop)
    (hkL2 : Tendsto (fun m => ((k m : ℝ) / (N m : ℝ)) * (L m) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m =>
      (C₁ * (((k m : ℝ) * L m / (N m : ℝ)) ^ 2 / S m) + C₂ / (N m : ℝ)) /
        ((k m : ℝ) / (N m : ℝ))) atTop (𝓝 0) :=
  Proofs.lemma_6_5_eta_vanishing N k S L C₁ C₂ hN_pos hk_inf hS_inf hkL2

/-- Proposition 6.1 full contradiction assembly: combining `eq:inner-real-gain`,
    `T² ≤ k (V + k / a²)`, and the Beta-series secant lower bound contradicts weak failure
    `d |I| ≤ 1` when `k = o(log(c N r))`. -/
theorem prop_6_1_full_contradiction_assembly
    (a c c' C C_v C_e : ℝ) (ha : 0 < a) (hc : 0 < c) (hc' : 0 < c')
    (N k : ℕ → ℕ) (r V T v α_norm I_norm : ℕ → ℝ)
    (hN_pos : ∀ᶠ m in atTop, 0 < N m)
    (hk_pos : ∀ᶠ m in atTop, 1 ≤ k m)
    (hr_pos : ∀ᶠ m in atTop, 0 < r m)
    (hV_nonneg : ∀ m, 0 ≤ V m)
    (hNr_inf : Tendsto (fun m => (N m : ℝ) * r m) atTop atTop)
    (hk_olog : Tendsto (fun m => (k m : ℝ) / Real.log (c * (N m : ℝ) * r m)) atTop (𝓝 0))
    (hk_oN : Tendsto (fun m => (k m : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (hv_nonneg : ∀ m, 0 ≤ v m)
    (hv_zero : Tendsto v atTop (𝓝 0))
    (hα : ∀ᶠ m in atTop, 1 ≤ α_norm m)
    (hT2 : ∀ᶠ m in atTop, (T m) ^ 2 ≤ (k m : ℝ) * (V m + (k m : ℝ) / a ^ 2))
    (hI_lower : ∀ᶠ m in atTop,
      α_norm m * (1 + ((k m : ℝ) / 4 + (V m / (N m : ℝ)) * (Real.log (c * (N m : ℝ) * r m) - (k m : ℝ))) / (N m : ℝ)
        - C * (T m) ^ 2 / ((N m : ℝ) ^ 2))
        - C_v * v m / (N m : ℝ) - C_e * Real.exp (-c' * (N m : ℝ)) ≤
      ((N m + k m + 1 : ℕ) : ℝ) * I_norm m)
    (hweak : ∀ᶠ m in atTop, ((N m + k m + 1 : ℕ) : ℝ) * I_norm m ≤ 1) :
    False :=
  Proofs.prop_6_1_full_contradiction_assembly a c c' C C_v C_e ha hc hc' N k r V T v α_norm I_norm
    hN_pos hk_pos hr_pos hV_nonneg hNr_inf hk_olog hk_oN hv_nonneg hv_zero hα hT2 hI_lower hweak

/-- Theorem 1.1 Section 6.3 Fourier upper-bound assembly: combining `u₁² + u₂² ≤ (R cos ϑ - L)²`
    with term bounds (i)–(iv) yields `∫₀^{2π} (u₁² + u₂²) dϑ ≤ π R² (1 + (3/2 + C ϱ₁ + ε) k / N)`. -/
theorem thm_1_1_fourier_upper_bound_assembly
    (R : ℝ) (hR : 0 < R) (N k_in k_out : ℕ) (hN : 0 < N)
    (u₁ u₂ L L_Ψ : ℝ → ℝ) (z_log : Fin (k_in + k_out) → ℝ → ℝ)
    (c_const C_Ψ C_in ϱ₁ ε_sq ε_Ψ ε_in ε_out : ℝ)
    (hdom : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      u₁ θ ^ 2 + u₂ θ ^ 2 ≤ (R * Real.cos θ - L θ) ^ 2)
    (hdecomp : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      L θ = c_const + (∑ i : Fin (k_in + k_out), z_log i θ) + L_Ψ θ)
    (hint_u : IntervalIntegrable (fun θ => u₁ θ ^ 2 + u₂ θ ^ 2) MeasureTheory.volume 0 (2 * Real.pi))
    (hint_L : IntervalIntegrable L MeasureTheory.volume 0 (2 * Real.pi))
    (hint_L2 : IntervalIntegrable (fun θ => L θ ^ 2) MeasureTheory.volume 0 (2 * Real.pi))
    (hint_LΨ : IntervalIntegrable (fun θ => Real.cos θ * L_Ψ θ) MeasureTheory.volume 0 (2 * Real.pi))
    (hint_z : ∀ i, IntervalIntegrable (fun θ => Real.cos θ * z_log i θ) MeasureTheory.volume 0 (2 * Real.pi))
    (hsq : (∫ θ in (0 : ℝ)..(2 * Real.pi), L θ ^ 2) ≤
      Real.pi * R ^ 2 * ε_sq * (((k_in + k_out : ℕ) : ℝ) / (N : ℝ)))
    (hΨ : -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * L_Ψ θ) ≤
      Real.pi * R ^ 2 * (C_Ψ * ϱ₁ + ε_Ψ) * (((k_in + k_out : ℕ) : ℝ) / (N : ℝ)))
    (hin : ∀ i : Fin (k_in + k_out), i.1 < k_in →
      -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * z_log i θ) ≤
        Real.pi * R ^ 2 / (N : ℝ) * (1 + C_in * ϱ₁ + ε_in))
    (hout : ∀ i : Fin (k_in + k_out), k_in ≤ i.1 →
      -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * z_log i θ) ≤
        Real.pi * R ^ 2 / (N : ℝ) * (3 / 2 + ε_out))
    (hC_in : 0 ≤ C_in * ϱ₁ + ε_in)
    (hε_out : 0 ≤ ε_out) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (u₁ θ ^ 2 + u₂ θ ^ 2)) ≤
      Real.pi * R ^ 2 *
        (1 + (3 / 2 + (C_Ψ + C_in) * ϱ₁ + (ε_sq + ε_Ψ + ε_in + ε_out)) *
          (((k_in + k_out : ℕ) : ℝ) / (N : ℝ))) :=
  Proofs.thm_1_1_fourier_upper_bound_assembly R hR N k_in k_out hN u₁ u₂ L L_Ψ z_log
    c_const C_Ψ C_in ϱ₁ ε_sq ε_Ψ ε_in ε_out hdom hdecomp hint_u hint_L hint_L2 hint_LΨ hint_z
    hsq hΨ hin hout hC_in hε_out

/-- Final two-phase contradiction core in the proof of Theorem 1.1:
    comparing `1 + (3/2 + C ϱ₁ + o(1)) k / N` against `(1 - o(k/N)) (N + k + 1)² / (N + 1 + |v_c|)²`. -/
theorem thm_1_1_final_contradiction_core
    (N k : ℕ → ℕ) (vc errU errL : ℕ → ℝ) (C ϱ₁ : ℝ)
    (hCϱ : C * ϱ₁ < 1 / 4)
    (hN_pos : ∀ᶠ m in atTop, 0 < N m)
    (hk_inf : Tendsto (fun m => (k m : ℝ)) atTop atTop)
    (hk_oN : Tendsto (fun m => (k m : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (hvc_nonneg : ∀ m, 0 ≤ vc m)
    (hvc_zero : Tendsto vc atTop (𝓝 0))
    (herrU : Tendsto errU atTop (𝓝 0))
    (herrL : Tendsto errL atTop (𝓝 0))
    (hineq : ∀ᶠ m in atTop,
      (1 - errL m * ((k m : ℝ) / (N m : ℝ))) *
        (((N m + k m + 1 : ℕ) : ℝ) ^ 2 / (((N m + 1 : ℕ) : ℝ) + vc m) ^ 2) ≤
      1 + (3 / 2 + C * ϱ₁ + errU m) * ((k m : ℝ) / (N m : ℝ))) :
    False :=
  Proofs.thm_1_1_final_contradiction_core N k vc errU errL C ϱ₁ hCϱ hN_pos hk_inf hk_oN
    hvc_nonneg hvc_zero herrU herrL hineq

/-! ### Main Theorems & Remaining Open Paper Claims -/

/-- Theorem 1.1 (`thm:large`): Large-degree resolution of the dual Smale mean value conjecture,
    with both directions of the equality characterization. -/
theorem thm_1_1_large_degree :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ (d : ℕ), d₀ ≤ d →
      ∀ (P : ℂ[X]) (a : ℂ), P.natDegree = d → P.derivative.eval a ≠ 0 →
        1 / (d : ℝ) ≤ dualSmaleD P a ∧
        (dualSmaleD P a = 1 / (d : ℝ) ↔ IsExtremalForm d P) := by
  sorry

/-- Theorem 1.2 (`thm:asymp`), Part 1: Sharp asymptotic constant `lim_{d → ∞} d * D_min(d) = 1`. -/
theorem thm_1_2_asymptotic_constant :
    Tendsto (fun d : ℕ => (d : ℝ) * Dmin d) atTop (𝓝 1) :=
  Proofs.thm_1_2_asymptotic_constant_unconditional

/-- Theorem 1.2 (`thm:asymp`), Part 2 (full-sequence rigidity with all derivatives):
    along any normalized first-inverse-unit sequence with `d * D(P_d) → 1`,
    (a) `P_d(z) - A_d (1 - exp(-z / A_d)) → 0` locally uniformly on `ℂ` with all derivatives,
        and `min_{P_d'(c) = 0} |c| → ∞`;
    (b) along the full sequence, the empirical variance of `c / d` tends to `0` and the modulus
        of its centroid tends to `1`. -/
theorem thm_1_2_rigidity_full_sequence
    (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A c₁ : ℕ → ℂ)
    (hnorm : ∀ d, 2 ≤ d → IsNormalized d (P d))
    (hinv : ∀ d, 2 ≤ d → IsFirstInverseBranch (P d) (f d) 1)
    (hsing : ∀ d, 2 ≤ d → IsFirstSingularTarget (P d) (f d) 1 (A d) (c₁ d))
    (hlim : Tendsto (fun d : ℕ => (d : ℝ) * dualSmaleD0 (P d)) atTop (𝓝 1)) :
    (∀ (m : ℕ) (K : Set ℂ), IsCompact K → ∀ ε > 0, ∀ᶠ d in atTop, ∀ z ∈ K,
      ‖iteratedDeriv m (fun w : ℂ => (P d).eval w - A d * (1 - Complex.exp (-w / A d))) z‖ < ε) ∧
    Tendsto (fun d : ℕ => minCritRadius (P d)) atTop atTop ∧
    Tendsto (fun d : ℕ => empiricalVariance (P d)) atTop (𝓝 0) ∧
    Tendsto (fun d : ℕ => ‖empiricalCentroid (P d)‖) atTop (𝓝 1) := by
  sorry

/-- Theorem 1.2 (`thm:asymp`), Part 2(b) weak-convergence subsequence rigidity:
    along any strictly increasing subsequence `d_k` on which `A_{d_k} → A ∈ 𝕋` and the empirical
    joint law of `(c / d_k, P_{d_k}(c))` converges weakly to a linear functional `μ` (on continuous
    bounded functions), `μ` is the point mass `δ_{(u₀, A)}` for some `u₀ ∈ 𝕋`. -/
theorem thm_1_2_rigidity_weak_subsequence
    (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A c₁ : ℕ → ℂ) (subseq : ℕ → ℕ) (Alim : ℂ)
    (hsub : StrictMono subseq)
    (hnorm : ∀ d, 2 ≤ d → IsNormalized d (P d))
    (hinv : ∀ d, 2 ≤ d → IsFirstInverseBranch (P d) (f d) 1)
    (hsing : ∀ d, 2 ≤ d → IsFirstSingularTarget (P d) (f d) 1 (A d) (c₁ d))
    (hlim : Tendsto (fun d : ℕ => (d : ℝ) * dualSmaleD0 (P d)) atTop (𝓝 1))
    (hAlim : Tendsto (fun k => A (subseq k)) atTop (𝓝 Alim))
    (μ : (ℂ × ℂ → ℝ) → ℝ)
    (hweak : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      Tendsto (fun k =>
        let d := subseq k
        (((d - 1 : ℕ) : ℝ)⁻¹) *
          ((criticalCopies (P d)).map (fun c => φ (c / (d : ℂ), (P d).eval c))).sum)
        atTop (𝓝 (μ φ))) :
    ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧
      ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
        μ φ = φ (u₀, Alim) :=
  Proofs.thm_1_2_rigidity_weak_subsequence_unconditional P f A c₁ subseq Alim hsub hnorm hinv hsing hlim hAlim μ hweak

/-- Theorem 1.3 (`thm:linear`): Unconditional all-degree linear bound `D(P, a) > 2 / (5 d)`
    for every `d ≥ 2`, every complex polynomial `P` of degree `d`, and every `a` with `P'(a) ≠ 0`,
    proved from Lean's three standard axioms alone. -/
theorem thm_1_3_linear_bound (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    2 / (5 * (d : ℝ)) < dualSmaleD P a :=
  Proofs.thm_1_3_linear_bound_unconditional d hd P hdeg a ha

/-- Proposition 2.4 (`prop:local-mass`): Unconditional localized target-disc mass lower bound
    (and its `δ = 1/4` specialization `> 1 / (25 d)`), proved from Lean's three standard axioms alone. -/
theorem prop_2_4_local_mass (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P)
    (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ)
    (hinv : IsFirstInverseBranch P f ρ)
    (hsing : IsFirstSingularTarget P f ρ v c₁) :
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      4 * δ * (1 - δ) ^ 2 / (3 * (1 + δ) * (4 - δ) * (d : ℝ)) < localMassSum P v c₁ δ) ∧
    1 / (25 * (d : ℝ)) < localMassSum P v c₁ (1 / 4) :=
  Proofs.prop_2_4_local_mass_unconditional d hd P hP f ρ v c₁ hinv hsing

/-- Proposition 3.1 (`prop:lemniscate-scale`): Unconditional macroscopic scale control
    (both displays of `eq:RG-scale`), proved from Lean's three standard axioms alone. -/
theorem prop_3_1_lemniscate_scale (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P) :
    ∃ (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ),
      IsFirstInverseBranch P f ρ ∧
      IsFirstSingularTarget P f ρ v c₁ ∧
      let X := (d : ℝ) * dualSmaleD0 P
      let K := 4 * (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ))
      ((maxCritRadius P * critGeomMean P) / 4) ^ (d - 1) / 2 ≤ X ∧
      1 / (4 * K ^ (25 * X ^ 2)) ≤ (d : ℝ) * ρ / maxCritRadius P ∧
      (d : ℝ) * ρ / maxCritRadius P ≤ X :=
  Proofs.prop_3_1_lemniscate_scale_given_conformal Proofs.section2_conformal_height_fact d hd P hP

/-- Proposition 5.1 (`prop:bounded-spread`): Bounded-spread strictness. -/
theorem prop_5_1_bounded_spread (K : ℝ) (hK : 1 ≤ K) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ (d : ℕ), d₀ ≤ d →
      ∀ (P : ℂ[X]), IsNormalized d P → ¬ IsExtremalForm d P →
        maxCritRadius P / minCritRadius P ≤ K →
        1 < (d : ℝ) * dualSmaleD0 P := by
  sorry

/-! ## NOT stated
(N1) [library] Remaining open full-paper targets (`thm_1_1_large_degree`, `thm_1_2_rigidity_full_sequence`, `prop_5_1_bounded_spread`) and intermediate Section 3.3--6.2 lemmas not separately declared as paper-matched rows in `Statements.lean`: Section 2 conformal-height machinery (Lemma 2.1, Corollary 2.2, Lemma 2.3), unconditional `prop_2_4_local_mass`, `prop_3_1_lemniscate_scale`, `thm_1_3_linear_bound`, `thm_1_2_asymptotic_constant`, and `thm_1_2_rigidity_weak_subsequence` are proved unconditionally in `Statements.lean`; additional supporting analytic machinery for Sections 3.3--6.2 (filled lemniscates, planar multiphase ACF, Schlicht/Koebe bounds, coalescence/tract covering, and Section 6.2 harmonic barriers) is proved in compiled supporting modules under `DualSmale/Proofs/` but is not independently matched row-by-row to paper statements in `Statements.lean`.
-/

end DualSmale.Paper
end
end
