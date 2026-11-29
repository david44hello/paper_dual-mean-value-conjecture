/-
DualSmale — planar multiphase Dirichlet-energy monotonicity and Alt–Caffarelli–Friedman
mean-square bounds (Lemma 4.1(a), (b), (c)).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Proofs.MultiphaseCore
public import DualSmale.Proofs.MultiphasePlanar
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

/-! ### Part 1: Real Partial Derivatives, Polar Energies & Subharmonic Phases -/

/-- Real partial derivative `∂_x v(z)` of a scalar function `v : ℂ → ℝ`. -/
def partialX (v : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ v z 1

/-- Real partial derivative `∂_y v(z)` of a scalar function `v : ℂ → ℝ`. -/
def partialY (v : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ v z Complex.I

/-- Squared Euclidean gradient `|∇v(z)|² = (∂_x v)² + (∂_y v)²`. -/
def gradSqReal (v : ℂ → ℝ) (z : ℂ) : ℝ := (partialX v z) ^ 2 + (partialY v z) ^ 2

/-- Real Laplacian `Δv(z) = ∂_{xx} v(z) + ∂_{yy} v(z)`. -/
def laplacianReal (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  partialX (partialX v) z + partialY (partialY v) z

/-- Phase gradient squared `|∇w(z)|²` on `{w > 0}`, extended by `0` on `{w ≤ 0}`. -/
def phaseGradSq (w : ℂ → ℝ) (z : ℂ) : ℝ :=
  if 0 < w z then gradSqReal w z else 0

/-- Circle mean-square integral `m_w(z₀, r) = ∫₀^{2π} w(z₀ + r e^{iθ})² dθ`. -/
def circleMeanSq (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2

/-- Circle average `(2π)⁻¹ ∫₀^{2π} w(z₀ + r e^{iθ}) dθ`. -/
def circleMean (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Radial derivative density `e_w(z₀, r) = r ∫₀^{2π} |∇w(z₀ + r e^{iθ})|² dθ` of `I_w(z₀, r)`. -/
def circleEnergyDensity (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    phaseGradSq w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Planar Dirichlet energy `I_w(z₀, r) = ∫₀^r ρ ∫₀^{2π} |∇w(z₀ + ρ e^{iθ})|² dθ dρ`. -/
def dirichletEnergy (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, circleEnergyDensity w z₀ ρ

/-- Disc average `avg_{B(z₀, r)} w² = (π r²)⁻¹ ∫₀^r ρ m_w(z₀, ρ) dρ`. -/
def discAvgSq (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  (Real.pi * r ^ 2)⁻¹ * ∫ ρ in (0 : ℝ)..r, ρ * circleMeanSq w z₀ ρ

/-- Angular measure `θ_w(z₀, r) = |{θ ∈ (0, 2π) : w(z₀ + r e^{iθ}) > 0}|` on `∂B(z₀, r)`. -/
def posAngleMeasure (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  MeasureTheory.volume.real
    {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
      0 < w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))}

/-- Nonnegative continuous locally Lipschitz subharmonic phase on `B(z₀, R)` that is `C²` with
    `Δw ≥ 0` on its open positivity set `{w > 0} ∩ B(z₀, R)`. Every phase in Sections 4–6
    (`H_i`, `P`, `N_i`, `p_d`, `n_d`, `u_1`, `u_2`) satisfies this structure. -/
structure IsSubharmonicPhase (w : ℂ → ℝ) (z₀ : ℂ) (R : ℝ) : Prop where
  nonneg : ∀ z ∈ Metric.ball z₀ R, 0 ≤ w z
  continuousOn : ContinuousOn w (Metric.ball z₀ R)
  grad_bounded : ∀ r, 0 < r → r < R →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ Metric.closedBall z₀ r, 0 < w z → gradSqReal w z ≤ L ^ 2
  contDiffOn_pos : ContDiffOn ℝ 2 w {z ∈ Metric.ball z₀ R | 0 < w z}
  laplacian_nonneg_pos : ∀ z ∈ Metric.ball z₀ R, 0 < w z → 0 ≤ laplacianReal w z

lemma phaseGradSq_nonneg (w : ℂ → ℝ) (z : ℂ) : 0 ≤ phaseGradSq w z := by
  unfold phaseGradSq gradSqReal
  split_ifs <;> positivity

lemma gradSqReal_nonneg (v : ℂ → ℝ) (z : ℂ) : 0 ≤ gradSqReal v z := by
  unfold gradSqReal; positivity

lemma IsSubharmonicPhase.isOpen_pos {w : ℂ → ℝ} {z₀ : ℂ} {R : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) :
    IsOpen {z ∈ Metric.ball z₀ R | 0 < w z} := by
  have h1 : IsOpen (Metric.ball z₀ R ∩ w ⁻¹' Set.Ioi 0) :=
    hw.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
  convert h1 using 1; ext z; simp

lemma IsSubharmonicPhase.mono_radius {w : ℂ → ℝ} {z₀ : ℂ} {R R' : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hR' : R' ≤ R) :
    IsSubharmonicPhase w z₀ R' where
  nonneg z hz := hw.nonneg z (Metric.ball_subset_ball hR' hz)
  continuousOn := hw.continuousOn.mono (Metric.ball_subset_ball hR')
  grad_bounded r hr0 hrR' := hw.grad_bounded r hr0 (lt_of_lt_of_le hrR' hR')
  contDiffOn_pos := hw.contDiffOn_pos.mono (fun z hz => ⟨Metric.ball_subset_ball hR' hz.1, hz.2⟩)
  laplacian_nonneg_pos z hz hpos := hw.laplacian_nonneg_pos z (Metric.ball_subset_ball hR' hz) hpos

lemma IsSubharmonicPhase.shift_ball {w : ℂ → ℝ} {z₀ y : ℂ} {R ρ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hsub : Metric.ball y ρ ⊆ Metric.ball z₀ R) :
    IsSubharmonicPhase w y ρ where
  nonneg z hz := hw.nonneg z (hsub hz)
  continuousOn := hw.continuousOn.mono hsub
  grad_bounded r hr0 hrρ := by
    have hcomp : IsCompact (Metric.closedBall y r) := isCompact_closedBall y r
    have hcsub : Metric.closedBall y r ⊆ Metric.ball z₀ R :=
      (Metric.closedBall_subset_ball hrρ).trans hsub
    -- `closedBall y r ⊆ closedBall z₀ (‖y - z₀‖ + r)` and `‖y - z₀‖ + r < R`!
    have hdist_lt : dist y z₀ + r < R := by
      -- Since `y + r * ... ∈ closedBall y r ⊆ ball z₀ R`, pick the point furthest from `z₀`!
      by_cases hyz : y = z₀
      · subst hyz
        have h0 : dist y y + r = r := by simp
        rw [h0]
        have hmem := hcsub (Metric.mem_closedBall_self hr0.le)
        -- Actually pick a point at distance `r` from `y`!
        have hmemr : y + (r : ℂ) ∈ Metric.closedBall y r := by
          simp [Metric.mem_closedBall, dist_eq_norm, Real.norm_of_nonneg hr0.le]
        have := hcsub hmemr
        simpa [Metric.mem_ball, dist_eq_norm, Real.norm_of_nonneg hr0.le] using this
      · set u : ℂ := (y - z₀) / (‖y - z₀‖ : ℂ)
        have hnorm_yz : 0 < ‖y - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
        have hu_norm : ‖u‖ = 1 := by
          dsimp [u]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_yz.le, div_self hnorm_yz.ne']
        have hmem : y + (r : ℂ) * u ∈ Metric.closedBall y r := by
          simp [Metric.mem_closedBall, dist_eq_norm, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, hu_norm]
        have hball := hcsub hmem
        rw [Metric.mem_ball, dist_eq_norm] at hball
        have hsum : y + (r : ℂ) * u - z₀ = ((‖y - z₀‖ + r : ℝ) : ℂ) * u := by
          dsimp [u]
          have hne : (‖y - z₀‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_yz.ne'
          push_cast
          field_simp [hne]
          ring
        rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu_norm, mul_one] at hball
        simpa [dist_eq_norm] using hball
    obtain ⟨L, hL0, hL⟩ := hw.grad_bounded (dist y z₀ + r) (by positivity) hdist_lt
    refine ⟨L, hL0, fun z hz hpos => hL z ?_ hpos⟩
    rw [Metric.mem_closedBall] at hz ⊢
    exact (dist_triangle z y z₀).trans (by linarith)
  contDiffOn_pos := hw.contDiffOn_pos.mono (fun z hz => ⟨hsub hz.1, hz.2⟩)
  laplacian_nonneg_pos z hz hpos := hw.laplacian_nonneg_pos z (hsub hz) hpos

/-- Linear decomposition of any real-differentiable `v : ℂ → ℝ` into `partialX` and `partialY`. -/
lemma hasFDerivAt_eq_partialXY {v : ℂ → ℝ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    HasFDerivAt v
      (Complex.reCLM.smulRight (partialX v z) + Complex.imCLM.smulRight (partialY v z)) z := by
  have hfd := hv.hasFDerivAt
  convert hfd using 1
  ext u
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, partialX, partialY]
  have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hu, map_add, map_smul, map_smul]
  simp [smul_eq_mul]

/-- Polar radial and angular derivatives of a real-differentiable function `v : ℂ → ℝ`. -/
lemma hasDerivAt_polar_radial {v : ℂ → ℝ} {z₀ : ℂ} {ρ θ : ℝ}
    (hv : DifferentiableAt ℝ v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :
    HasDerivAt (fun r : ℝ => v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Real.cos θ * partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
       Real.sin θ * partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ρ := by
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hlin : HasDerivAt (fun r : ℝ => z₀ + (r : ℂ) * e) e ρ := by
    simpa [one_mul] using ((hasDerivAt_id ρ).ofReal_comp.mul_const e).const_add z₀
  have hcomp := (hasFDerivAt_eq_partialXY hv).comp_hasDerivAt ρ hlin
  refine hcomp.congr_deriv ?_
  simp [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, smul_eq_mul]

lemma hasDerivAt_polar_angular {v : ℂ → ℝ} {z₀ : ℂ} {ρ θ : ℝ}
    (hv : DifferentiableAt ℝ v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :
    HasDerivAt (fun φ : ℝ => v (z₀ + (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
      (ρ * (-Real.sin θ * partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            Real.cos θ * partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) θ := by
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hexp : HasDerivAt (fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I)) (Complex.I * e) θ := by
    have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ) * Complex.I) Complex.I θ := by
      simpa [one_mul] using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
    exact (h1.cexp).congr_deriv (by dsimp [e]; ring)
  have hcurve : HasDerivAt (fun φ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      ((ρ : ℂ) * (Complex.I * e)) θ :=
    (hexp.const_mul (ρ : ℂ)).const_add z₀
  have hcomp := (hasFDerivAt_eq_partialXY hv).comp_hasDerivAt θ hcurve
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, e]
  have hre : ((ρ : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).re = -(ρ * Real.sin θ) := by
    simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have him : ((ρ : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im = ρ * Real.cos θ := by
    simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  ring

/-- Polar gradient identity `(u_ρ)² + (u_θ / ρ)² = |∇v|²`. -/
lemma polar_grad_sq_eq (θ vx vy : ℝ) :
    (Real.cos θ * vx + Real.sin θ * vy) ^ 2 +
      (-Real.sin θ * vx + Real.cos θ * vy) ^ 2 = vx ^ 2 + vy ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination (vx ^ 2 + vy ^ 2) * hcs

/-- Cauchy–Riemann formulas for `v = Re H` where `H : ℂ → ℂ` is holomorphic on an open set `U`:
    `v` is `C²` on `U`, `|∇v|² = |H'|²`, and `Δv = 0`. -/
theorem re_holomorphic_grad_and_laplacian {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H U) :
    ContDiffOn ℝ 2 (fun z => (H z).re) U ∧
    (∀ z ∈ U, partialX (fun w => (H w).re) z = (deriv H z).re ∧
      partialY (fun w => (H w).re) z = -(deriv H z).im ∧
      gradSqReal (fun w => (H w).re) z = ‖deriv H z‖ ^ 2 ∧
      laplacianReal (fun w => (H w).re) z = 0) := by
  have hH_an : AnalyticOnNhd ℂ H U := hH.analyticOnNhd hU
  have hH_cd : ContDiffOn ℝ 2 H U :=
    ((hH_an.contDiffOn hU.uniqueDiffOn).of_le le_top).restrict_scalars ℝ
  have hre_cd : ContDiffOn ℝ 2 (fun z => (H z).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn hH_cd
  have hpxy : ∀ z ∈ U,
      partialX (fun w => (H w).re) z = (deriv H z).re ∧
      partialY (fun w => (H w).re) z = -(deriv H z).im := by
    intro z hz
    have hdH := (hH.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hfd_H : HasFDerivAt H (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv H z)) z :=
      hdH.hasFDerivAt
    have hfd_re : HasFDerivAt (fun w => (H w).re)
        (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv H z)).restrictScalars ℝ)) z :=
      Complex.reCLM.hasFDerivAt.comp z (hfd_H.restrictScalars ℝ)
    have hfderiv_eq := hfd_re.fderiv
    constructor
    · simp [partialX, hfderiv_eq]
    · simp [partialY, hfderiv_eq]
  refine ⟨hre_cd, fun z hz => ?_⟩
  obtain ⟨hpx, hpy⟩ := hpxy z hz
  have hgsq : gradSqReal (fun w => (H w).re) z = ‖deriv H z‖ ^ 2 := by
    rw [gradSqReal, hpx, hpy, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hH'_diff : DifferentiableOn ℂ (deriv H) U :=
    (hH_an.deriv).differentiableOn
  have hdH' := (hH'_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hpx_ev : partialX (fun w => (H w).re) =ᶠ[𝓝 z] fun w => (deriv H w).re :=
    Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hpxy w hw).1)
  have hpy_ev : partialY (fun w => (H w).re) =ᶠ[𝓝 z] fun w => -(deriv H w).im :=
    Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hpxy w hw).2)
  have hfd_H' : HasFDerivAt (deriv H)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv H) z)) z := hdH'.hasFDerivAt
  have hpxx : partialX (partialX (fun w => (H w).re)) z = (deriv (deriv H) z).re := by
    have h1 : HasFDerivAt (fun w => (deriv H w).re)
        (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv H) z)).restrictScalars ℝ)) z :=
      Complex.reCLM.hasFDerivAt.comp z (hfd_H'.restrictScalars ℝ)
    have h2 : fderiv ℝ (partialX (fun w => (H w).re)) z = fderiv ℝ (fun w => (deriv H w).re) z :=
      hpx_ev.fderiv_eq
    simp [partialX, h2, h1.fderiv]
  have hpyy : partialY (partialY (fun w => (H w).re)) z = -(deriv (deriv H) z).re := by
    have h1 : HasFDerivAt (fun w => -(deriv H w).im)
        ((-Complex.imCLM).comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv H) z)).restrictScalars ℝ)) z :=
      ((-Complex.imCLM).hasFDerivAt).comp z (hfd_H'.restrictScalars ℝ)
    have h2 : fderiv ℝ (partialY (fun w => (H w).re)) z = fderiv ℝ (fun w => -(deriv H w).im) z :=
      hpy_ev.fderiv_eq
    simp [partialY, h2, h1.fderiv]
  exact ⟨hpx, hpy, hgsq, by rw [laplacianReal, hpxx, hpyy, add_neg_cancel]⟩

/-- Positive part `(Re H)_+` of a holomorphic function on `B(z₀, R)` is an `IsSubharmonicPhase`. -/
theorem isSubharmonicPhase_re_pos_part {z₀ : ℂ} {R : ℝ} {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball z₀ R)) :
    IsSubharmonicPhase (fun z => max (H z).re 0) z₀ R := by
  have hre_cont : ContinuousOn (fun z => (H z).re) (Metric.ball z₀ R) :=
    Complex.continuous_re.comp_continuousOn hH.continuousOn
  have hmax_cont : ContinuousOn (fun z => max (H z).re 0) (Metric.ball z₀ R) :=
    continuous_max.comp_continuousOn (hre_cont.prodMk continuousOn_const)
  have hU_open : IsOpen {z ∈ Metric.ball z₀ R | 0 < max (H z).re 0} := by
    have h1 : IsOpen (Metric.ball z₀ R ∩ (fun z => max (H z).re 0) ⁻¹' Set.Ioi 0) :=
      hmax_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
    convert h1 using 1; ext z; simp
  have heq_pos : ∀ z ∈ {z ∈ Metric.ball z₀ R | 0 < max (H z).re 0},
      max (H z).re 0 = (H z).re := fun z hz => by
    have hpos : 0 < (H z).re := by
      rcases lt_max_iff.mp hz.2 with h | h
      · exact h
      · exact absurd h (lt_irrefl 0)
    exact max_eq_left hpos.le
  have hH_pos : DifferentiableOn ℂ H {z ∈ Metric.ball z₀ R | 0 < max (H z).re 0} :=
    hH.mono (fun _ hz => hz.1)
  obtain ⟨hcd_re, hprop_re⟩ := re_holomorphic_grad_and_laplacian hU_open hH_pos
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball z₀ R) :=
    ((hH.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
  refine
    { nonneg := fun _ _ => le_max_right _ _
      continuousOn := hmax_cont
      grad_bounded := fun r hr0 hrR => by
        have hcomp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
        have hcsub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
        obtain ⟨L, hL⟩ := hcomp.exists_bound_of_continuousOn (hH'_cont.mono hcsub)
        refine ⟨max L 0, le_max_right _ _, fun z hz hpos => ?_⟩
        have hzU : z ∈ {w ∈ Metric.ball z₀ R | 0 < max (H w).re 0} := ⟨hcsub hz, hpos⟩
        have hev : (fun w => max (H w).re 0) =ᶠ[𝓝 z] fun w => (H w).re :=
          Filter.eventually_of_mem (hU_open.mem_nhds hzU) heq_pos
        have hg_eq : gradSqReal (fun w => max (H w).re 0) z = gradSqReal (fun w => (H w).re) z := by
          simp [gradSqReal, partialX, partialY, hev.fderiv_eq]
        rw [hg_eq, (hprop_re z hzU).2.2.1]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hL z hz).trans (le_max_left _ _)) 2
      contDiffOn_pos := hcd_re.congr heq_pos
      laplacian_nonneg_pos := fun z hz hpos => by
        have hzU : z ∈ {w ∈ Metric.ball z₀ R | 0 < max (H w).re 0} := ⟨hz, hpos⟩
        have hev : (fun w => max (H w).re 0) =ᶠ[𝓝 z] fun w => (H w).re :=
          Filter.eventually_of_mem (hU_open.mem_nhds hzU) heq_pos
        have hpx_ev : partialX (fun w => max (H w).re 0) =ᶠ[𝓝 z] partialX (fun w => (H w).re) :=
          Filter.eventually_of_mem (hU_open.mem_nhds hzU) (fun w hw => by
            have hevw : (fun u => max (H u).re 0) =ᶠ[𝓝 w] fun u => (H u).re :=
              Filter.eventually_of_mem (hU_open.mem_nhds hw) heq_pos
            simp [partialX, hevw.fderiv_eq])
        have hpy_ev : partialY (fun w => max (H w).re 0) =ᶠ[𝓝 z] partialY (fun w => (H w).re) :=
          Filter.eventually_of_mem (hU_open.mem_nhds hzU) (fun w hw => by
            have hevw : (fun u => max (H u).re 0) =ᶠ[𝓝 w] fun u => (H u).re :=
              Filter.eventually_of_mem (hU_open.mem_nhds hw) heq_pos
            simp [partialY, hevw.fderiv_eq])
        have hlap_eq : laplacianReal (fun w => max (H w).re 0) z =
            laplacianReal (fun w => (H w).re) z := by
          simp [laplacianReal, partialX, partialY, hpx_ev.fderiv_eq, hpy_ev.fderiv_eq]
        rw [hlap_eq, (hprop_re z hzU).2.2.2] }

/-- `log⁺ |H(z)| = max (log ‖H z‖) 0` for a holomorphic function `H` on `B(z₀, R)` is an
    `IsSubharmonicPhase`. -/
theorem isSubharmonicPhase_log_norm_pos {z₀ : ℂ} {R : ℝ} {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball z₀ R)) :
    IsSubharmonicPhase (fun z => max (Real.log ‖H z‖) 0) z₀ R := by
  -- Note `Real.log ‖H z‖ > 0 ↔ 1 < ‖H z‖`, so on `{w > 0}` we have `H z ≠ 0` and locally
  -- `Real.log ‖H z‖ = (Complex.log (H z / H z_1) + ...).re`!
  have hw_cont : ContinuousOn (fun z => max (Real.log ‖H z‖) 0) (Metric.ball z₀ R) := by
    intro z hz
    by_cases hHz : H z = 0
    · -- Near `z` with `H z = 0`, `‖H w‖ < 1`, so `max (log ‖H w‖) 0 = 0`!
      have hH_c : ContinuousAt H z := hH.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
      have hlt : ∀ᶠ w in 𝓝 z, ‖H w‖ < 1 := by
        have hnorm : Tendsto (fun w => ‖H w‖) (𝓝 z) (𝓝 0) := by
          simpa [hHz] using hH_c.norm.tendsto
        exact hnorm.eventually (Iio_mem_nhds one_pos)
      have hev : (fun w => max (Real.log ‖H w‖) 0) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hlt] with w hw
        have hlog : Real.log ‖H w‖ ≤ 0 := by
          rcases eq_or_lt_of_le (norm_nonneg (H w)) with h0 | hpos
          · rw [← h0, Real.log_zero]
          · exact Real.log_nonpos hpos.le hw.le
        exact max_eq_right hlog
      exact ((continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℝ)) z).congr hev.symm).continuousWithinAt
    · have hH_c : ContinuousAt H z := hH.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
      have hlog_c : ContinuousAt (fun w => Real.log ‖H w‖) z :=
        ContinuousAt.comp (g := Real.log) (f := fun w => ‖H w‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hHz)) hH_c.norm
      exact (continuous_max.continuousAt.comp (hlog_c.prodMk continuousAt_const)).continuousWithinAt
  have hU_open : IsOpen {z ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H z‖) 0} := by
    have h1 : IsOpen (Metric.ball z₀ R ∩ (fun z => max (Real.log ‖H z‖) 0) ⁻¹' Set.Ioi 0) :=
      hw_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
    convert h1 using 1; ext z; simp
  have hnorm_gt1 : ∀ z ∈ {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0}, 1 < ‖H z‖ := by
    intro z hz
    have hlog_pos : 0 < Real.log ‖H z‖ := (lt_max_iff.mp hz.2).resolve_right (lt_irrefl 0)
    by_contra hle
    push_neg at hle
    rcases eq_or_lt_of_le (norm_nonneg (H z)) with h0 | hpos
    · rw [← h0, Real.log_zero] at hlog_pos; exact lt_irrefl 0 hlog_pos
    · linarith [Real.log_nonpos hpos.le hle]
  -- Local holomorphic log representation near every point `z ∈ U`:
  have hlocal : ∀ z ∈ {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0},
      ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0} ∧
      ∃ L : ℂ → ℂ, DifferentiableOn ℂ L V ∧
        (∀ w ∈ V, max (Real.log ‖H w‖) 0 = (L w).re) ∧
        (∀ w ∈ V, deriv L w = deriv H w / H w) := by
    intro z hz
    have hHz_ne : H z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (hnorm_gt1 z hz))
    have hH_c : ContinuousAt H z := hH.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz.1)
    let V : Set ℂ := {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0} ∩
      {w : ℂ | ‖H w / H z - 1‖ < 1}
    have hV_open : IsOpen V := by
      have hcont_q : ContinuousOn (fun w => ‖H w / H z - 1‖) (Metric.ball z₀ R) :=
        ((hH.continuousOn.div_const (H z)).sub continuousOn_const).norm
      have hopen2 : IsOpen (Metric.ball z₀ R ∩ (fun w => ‖H w / H z - 1‖) ⁻¹' Set.Iio 1) :=
        hcont_q.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio
      have : V = {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0} ∩
          (Metric.ball z₀ R ∩ (fun w => ‖H w / H z - 1‖) ⁻¹' Set.Iio 1) := by
        ext w; simp only [V, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iio]
        tauto
      rw [this]
      exact hU_open.inter hopen2
    have hzV : z ∈ V := ⟨hz, by simp [div_self hHz_ne]⟩
    let L : ℂ → ℂ := fun w => Complex.log (H w / H z) + (Real.log ‖H z‖ : ℂ)
    have hL_diff : DifferentiableOn ℂ L V := by
      intro w hw
      have hmem : 0 < (H w / H z).re := by
        have h1 : ‖H w / H z - 1‖ < 1 := hw.2
        have h2 : |(H w / H z - 1).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
        have h3 := (abs_lt.mp h2).1
        simp only [Complex.sub_re, Complex.one_re] at h3
        linarith
      have hlog_d : DifferentiableAt ℂ Complex.log (H w / H z) :=
        (Complex.hasDerivAt_log (Or.inl hmem)).differentiableAt
      have hq_d : DifferentiableAt ℂ (fun u => H u / H z) w :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1.1)).div_const (H z)
      exact ((hlog_d.comp w hq_d).add_const _).differentiableWithinAt
    have hL_re : ∀ w ∈ V, max (Real.log ‖H w‖) 0 = (L w).re := by
      intro w hw
      have hHw_ne : H w ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (hnorm_gt1 w hw.1))
      have hlog_pos : 0 < Real.log ‖H w‖ := Real.log_pos (hnorm_gt1 w hw.1)
      rw [max_eq_left hlog_pos.le]
      simp only [L, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div]
      rw [Real.log_div (norm_ne_zero_iff.mpr hHw_ne) (norm_ne_zero_iff.mpr hHz_ne)]
      ring
    have hL_deriv : ∀ w ∈ V, deriv L w = deriv H w / H w := by
      intro w hw
      have hmem : 0 < (H w / H z).re := by
        have h1 : ‖H w / H z - 1‖ < 1 := hw.2
        have h2 : |(H w / H z - 1).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
        have h3 := (abs_lt.mp h2).1
        simp only [Complex.sub_re, Complex.one_re] at h3
        linarith
      have hHw_ne : H w ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (hnorm_gt1 w hw.1))
      have hdH := (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1.1)).hasDerivAt
      have hdq : HasDerivAt (fun u => H u / H z) (deriv H w / H z) w := hdH.div_const (H z)
      have hdL : HasDerivAt L ((H w / H z)⁻¹ * (deriv H w / H z)) w := by
        simpa [L, Function.comp_def] using ((Complex.hasDerivAt_log (Or.inl hmem)).comp w hdq).add_const (Real.log ‖H z‖ : ℂ)
      rw [hdL.deriv]
      field_simp [hHz_ne, hHw_ne]
    exact ⟨V, hV_open, hzV, fun _ hw => hw.1, L, hL_diff, hL_re, hL_deriv⟩
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball z₀ R) :=
    ((hH.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
  refine
    { nonneg := fun _ _ => le_max_right _ _
      continuousOn := hw_cont
      grad_bounded := fun r hr0 hrR => by
        have hcomp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
        have hcsub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
        obtain ⟨L0, hL0⟩ := hcomp.exists_bound_of_continuousOn (hH'_cont.mono hcsub)
        refine ⟨max L0 0, le_max_right _ _, fun z hz hpos => ?_⟩
        have hzU : z ∈ {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0} := ⟨hcsub hz, hpos⟩
        obtain ⟨V, hV_open, hzV, _, L, hL_diff, hL_re, hL_deriv⟩ := hlocal z hzU
        obtain ⟨_, hL_prop⟩ := re_holomorphic_grad_and_laplacian hV_open hL_diff
        have hev : (fun w => max (Real.log ‖H w‖) 0) =ᶠ[𝓝 z] fun w => (L w).re :=
          Filter.eventually_of_mem (hV_open.mem_nhds hzV) hL_re
        have hg_eq : gradSqReal (fun w => max (Real.log ‖H w‖) 0) z = gradSqReal (fun w => (L w).re) z := by
          simp [gradSqReal, partialX, partialY, hev.fderiv_eq]
        rw [hg_eq, (hL_prop z hzV).2.2.1, hL_deriv z hzV, norm_div]
        have hHz_gt1 : 1 < ‖H z‖ := hnorm_gt1 z hzU
        have hdiv_le : ‖deriv H z‖ / ‖H z‖ ≤ max L0 0 :=
          (div_le_self (norm_nonneg _) hHz_gt1.le).trans ((hL0 z hz).trans (le_max_left _ _))
        exact pow_le_pow_left₀ (by positivity) hdiv_le 2
      contDiffOn_pos := by
        intro z hz
        obtain ⟨V, hV_open, hzV, _, L, hL_diff, hL_re, _⟩ := hlocal z hz
        obtain ⟨hcd_L, _⟩ := re_holomorphic_grad_and_laplacian hV_open hL_diff
        have hev : (fun w => max (Real.log ‖H w‖) 0) =ᶠ[𝓝 z] fun w => (L w).re :=
          Filter.eventually_of_mem (hV_open.mem_nhds hzV) hL_re
        exact ((hcd_L.contDiffAt (hV_open.mem_nhds hzV)).congr_of_eventuallyEq hev).contDiffWithinAt
      laplacian_nonneg_pos := fun z hz hpos => by
        have hzU : z ∈ {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0} := ⟨hz, hpos⟩
        obtain ⟨V, hV_open, hzV, _, L, hL_diff, hL_re, _⟩ := hlocal z hzU
        obtain ⟨_, hL_prop⟩ := re_holomorphic_grad_and_laplacian hV_open hL_diff
        have hpx_ev : partialX (fun w => max (Real.log ‖H w‖) 0) =ᶠ[𝓝 z] partialX (fun w => (L w).re) :=
          Filter.eventually_of_mem (hV_open.mem_nhds hzV) (fun w hw => by
            have hevw : (fun u => max (Real.log ‖H u‖) 0) =ᶠ[𝓝 w] fun u => (L u).re :=
              Filter.eventually_of_mem (hV_open.mem_nhds hw) hL_re
            simp [partialX, hevw.fderiv_eq])
        have hpy_ev : partialY (fun w => max (Real.log ‖H w‖) 0) =ᶠ[𝓝 z] partialY (fun w => (L w).re) :=
          Filter.eventually_of_mem (hV_open.mem_nhds hzV) (fun w hw => by
            have hevw : (fun u => max (Real.log ‖H u‖) 0) =ᶠ[𝓝 w] fun u => (L u).re :=
              Filter.eventually_of_mem (hV_open.mem_nhds hw) hL_re
            simp [partialY, hevw.fderiv_eq])
        have hlap_eq : laplacianReal (fun w => max (Real.log ‖H w‖) 0) z =
            laplacianReal (fun w => (L w).re) z := by
          simp [laplacianReal, partialX, partialY, hpx_ev.fderiv_eq, hpy_ev.fderiv_eq]
        rw [hlap_eq, (hL_prop z hzV).2.2.2] }

/-! ### Part 2: Smooth Convex Truncation `ψ_ε` and Global `C²` Regularization `w_ε = ψ_ε ∘ w` -/

/-- `C²` convex nondecreasing approximation `ψ_ε(t)` of `max t 0`, vanishing identically on `(-∞, ε]`
    and agreeing with `t - (3/2) ε` on `[2ε, ∞)`. -/
def smoothPosApprox (ε t : ℝ) : ℝ :=
  if t ≤ ε then 0
  else if t < 2 * ε then
    let s := (t - ε) / ε
    ε * (s ^ 3 - (1 / 2 : ℝ) * s ^ 4)
  else t - (3 / 2 : ℝ) * ε

/-- First derivative `ψ_ε'(t)` of `smoothPosApprox ε`. -/
def smoothPosApproxDeriv (ε t : ℝ) : ℝ :=
  if t ≤ ε then 0
  else if t < 2 * ε then
    let s := (t - ε) / ε
    3 * s ^ 2 - 2 * s ^ 3
  else 1

/-- Second derivative `ψ_ε''(t)` of `smoothPosApprox ε`. -/
def smoothPosApproxDeriv2 (ε t : ℝ) : ℝ :=
  if t ≤ ε then 0
  else if t < 2 * ε then
    let s := (t - ε) / ε
    (6 / ε) * s * (1 - s)
  else 0

lemma smoothPosApprox_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothPosApprox ε t := by
  unfold smoothPosApprox
  split_ifs with h1 h2
  · exact le_rfl
  · have hs0 : 0 ≤ (t - ε) / ε := div_nonneg (by linarith) hε.le
    have hs1 : (t - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    have hpoly : 0 ≤ ((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4 := by
      have : ((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4 =
          ((t - ε) / ε) ^ 3 * (1 - (1 / 2 : ℝ) * ((t - ε) / ε)) := by ring
      rw [this]
      exact mul_nonneg (pow_nonneg hs0 3) (by linarith)
    exact mul_nonneg hε.le hpoly
  · linarith

lemma smoothPosApprox_le_max {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    smoothPosApprox ε t ≤ max t 0 := by
  unfold smoothPosApprox
  split_ifs with h1 h2
  · exact le_max_right _ _
  · have hs0 : 0 ≤ (t - ε) / ε := div_nonneg (by linarith) hε.le
    have hs1 : (t - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    have hpoly : ((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4 ≤ (t - ε) / ε := by
      nlinarith [sq_nonneg ((t - ε) / ε), sq_nonneg (1 - (t - ε) / ε)]
    have hmul : ε * (((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4) ≤ ε * ((t - ε) / ε) :=
      mul_le_mul_of_nonneg_left hpoly hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at hmul
    exact (by linarith : ε * (((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4) ≤ t).trans
      (le_max_left _ _)
  · exact (by linarith : t - (3 / 2 : ℝ) * ε ≤ t).trans (le_max_left _ _)

lemma smoothPosApprox_ge_sub {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    max t 0 - 2 * ε ≤ smoothPosApprox ε t := by
  unfold smoothPosApprox
  split_ifs with h1 h2
  · rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht]; linarith
    · rw [max_eq_left ht.le]; linarith
  · have hnn : 0 ≤ ε * (((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4) := by
      have hs0 : 0 ≤ (t - ε) / ε := div_nonneg (by linarith) hε.le
      have hs1 : (t - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
      have : ((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4 =
          ((t - ε) / ε) ^ 3 * (1 - (1 / 2 : ℝ) * ((t - ε) / ε)) := by ring
      rw [this]
      exact mul_nonneg hε.le (mul_nonneg (pow_nonneg hs0 3) (by linarith))
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ t)]
    linarith
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ t)]
    linarith

lemma smoothPosApproxDeriv_bounds {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothPosApproxDeriv ε t ∧ smoothPosApproxDeriv ε t ≤ 1 := by
  unfold smoothPosApproxDeriv
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · have hs0 : 0 ≤ (t - ε) / ε := div_nonneg (by linarith) hε.le
    have hs1 : (t - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    constructor
    · nlinarith [sq_nonneg ((t - ε) / ε)]
    · have hid : 1 - (3 * ((t - ε) / ε) ^ 2 - 2 * ((t - ε) / ε) ^ 3) =
          (1 - (t - ε) / ε) ^ 2 * (1 + 2 * ((t - ε) / ε)) := by ring
      have : 0 ≤ (1 - (t - ε) / ε) ^ 2 * (1 + 2 * ((t - ε) / ε)) := by positivity
      linarith
  · exact ⟨zero_le_one, le_rfl⟩

lemma smoothPosApproxDeriv2_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothPosApproxDeriv2 ε t := by
  unfold smoothPosApproxDeriv2
  split_ifs with h1 h2
  · exact le_rfl
  · have hs0 : 0 ≤ (t - ε) / ε := div_nonneg (by linarith) hε.le
    have hs1 : (t - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    have h1ms : 0 ≤ 1 - (t - ε) / ε := sub_nonneg.mpr hs1
    positivity
  · exact le_rfl

lemma smoothPosApproxDeriv_eq_zero_of_le {ε t : ℝ} (ht : t ≤ ε) :
    smoothPosApproxDeriv ε t = 0 := by
  unfold smoothPosApproxDeriv; rw [if_pos ht]

lemma smoothPosApproxDeriv_eq_one_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : 2 * ε ≤ t) :
    smoothPosApproxDeriv ε t = 1 := by
  unfold smoothPosApproxDeriv
  rw [if_neg (by linarith), if_neg (by linarith)]

lemma smoothPosApprox_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (smoothPosApprox ε) (smoothPosApproxDeriv ε t) t := by
  rcases lt_trichotomy t ε with hlt | heq | hgt
  · have hev : smoothPosApprox ε =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) (fun x hx => by
        unfold smoothPosApprox; rw [if_pos (le_of_lt hx)])
    have hval : smoothPosApproxDeriv ε t = 0 := smoothPosApproxDeriv_eq_zero_of_le hlt.le
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · subst t
    -- At `t = ε`: derivative is `0` since `|ψ_ε(x)| ≤ (x - ε)^3 / ε^2` for `x ∈ (ε, 2ε)`.
    have hval : smoothPosApproxDeriv ε ε = 0 := smoothPosApproxDeriv_eq_zero_of_le le_rfl
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < η * ε ^ 2))))] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh1 : |h| < ε := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : |h| < Real.sqrt (η * ε ^ 2) := lt_of_lt_of_le hh (min_le_right _ _)
    rw [dist_zero_right, Real.norm_eq_abs]
    simp only [smul_eq_mul, smoothPosApprox, le_refl, ↓reduceIte, sub_zero]
    by_cases hhle : ε + h ≤ ε
    · rw [if_pos hhle, mul_zero, abs_zero]; exact hη
    · have hhpos : 0 < h := by linarith
      have hh2e : ε + h < 2 * ε := by linarith [(abs_lt.mp hh1).2]
      rw [if_neg hhle, if_pos hh2e]
      have hsimp : h⁻¹ * (ε * (((ε + h - ε) / ε) ^ 3 - 1 / 2 * ((ε + h - ε) / ε) ^ 4)) =
          (h ^ 2 / ε ^ 2) * (1 - h / (2 * ε)) := by
        field_simp [hε.ne', hhpos.ne']; ring
      rw [hsimp, abs_of_nonneg (by
        have : h / (2 * ε) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        exact mul_nonneg (by positivity) (by linarith))]
      have hsq : h ^ 2 < η * ε ^ 2 := by
        have hlt_sq := pow_lt_pow_left₀ hh2 (abs_nonneg h) two_ne_zero
        rw [sq_abs, Real.sq_sqrt (by positivity)] at hlt_sq
        exact hlt_sq
      have hdiv_lt : h ^ 2 / ε ^ 2 < η := (div_lt_iff₀ (sq_pos_of_pos hε)).mpr hsq
      have hfac : 1 - h / (2 * ε) ≤ 1 := by linarith [div_nonneg hhpos.le (by positivity : (0 : ℝ) ≤ 2 * ε)]
      nlinarith [div_nonneg (sq_nonneg h) (sq_nonneg ε)]
  · rcases lt_trichotomy t (2 * ε) with hlt2 | heq2 | hgt2
    · have hev : smoothPosApprox ε =ᶠ[𝓝 t]
          fun x => ε * (((x - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((x - ε) / ε) ^ 4) := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
        unfold smoothPosApprox
        rw [if_neg (not_le_of_gt hx.1), if_pos hx.2]
      have hs : HasDerivAt (fun x : ℝ => (x - ε) / ε) (1 / ε) t := by
        simpa using ((hasDerivAt_id' t).sub_const ε).div_const ε
      have hd : HasDerivAt (fun x : ℝ => ε * (((x - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((x - ε) / ε) ^ 4))
          (smoothPosApproxDeriv ε t) t := by
        have h1 := ((hs.fun_pow 3).fun_sub ((hs.fun_pow 4).const_mul (1 / 2 : ℝ))).const_mul ε
        refine h1.congr_deriv ?_
        unfold smoothPosApproxDeriv
        rw [if_neg (not_le_of_gt hgt), if_pos hlt2]
        simp only [Nat.reduceSub, Nat.cast_ofNat]
        field_simp [hε.ne']
        ring
      exact hd.congr_of_eventuallyEq hev
    · subst t
      -- At `t = 2ε`: derivative is `1`!
      have hval : smoothPosApproxDeriv ε (2 * ε) = 1 :=
        smoothPosApproxDeriv_eq_one_of_ge hε le_rfl
      rw [hval, hasDerivAt_iff_tendsto_slope_zero]
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < η * ε ^ 2 / 3))))] with h hne hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have hh1 : |h| < ε := lt_of_lt_of_le hh (min_le_left _ _)
      have hh2 : |h| < Real.sqrt (η * ε ^ 2 / 3) := lt_of_lt_of_le hh (min_le_right _ _)
      rw [dist_eq_norm, Real.norm_eq_abs]
      have hbase : smoothPosApprox ε (2 * ε) = (1 / 2 : ℝ) * ε := by
        unfold smoothPosApprox
        rw [if_neg (by linarith), if_neg (lt_irrefl _)]; ring
      by_cases hhge : 0 ≤ h
      · have hval2 : smoothPosApprox ε (2 * ε + h) = 2 * ε + h - (3 / 2 : ℝ) * ε := by
          unfold smoothPosApprox
          rw [if_neg (by linarith), if_neg (by linarith)]
        by_cases hh0 : h = 0
        · exact absurd hh0 hne
        · rw [smul_eq_mul, hval2, hbase]
          have : h⁻¹ * (2 * ε + h - 3 / 2 * ε - 1 / 2 * ε) - 1 = 0 := by
            field_simp [hh0]; ring
          rw [this, abs_zero]; exact hη
      · push_neg at hhge
        have hgt_e : ε < 2 * ε + h := by linarith [(abs_lt.mp hh1).1]
        have hval2 : smoothPosApprox ε (2 * ε + h) =
            ε * (((2 * ε + h - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((2 * ε + h - ε) / ε) ^ 4) := by
          unfold smoothPosApprox
          rw [if_neg (not_le_of_gt hgt_e), if_pos (by linarith)]
        rw [smul_eq_mul, hval2, hbase]
        have hid : h⁻¹ * (ε * (((2 * ε + h - ε) / ε) ^ 3 - 1 / 2 * ((2 * ε + h - ε) / ε) ^ 4) - 1 / 2 * ε) - 1 =
            -((h ^ 2 / ε ^ 2) * (1 + h / (2 * ε))) := by
          field_simp [hε.ne', hhge.ne]; ring
        rw [hid, abs_neg, abs_of_nonneg (by
          have : -1 ≤ h / (2 * ε) := by
            rw [le_div_iff₀ (by positivity)]; linarith [(abs_lt.mp hh1).1]
          exact mul_nonneg (by positivity) (by linarith))]
        have hsq : h ^ 2 < η * ε ^ 2 / 3 := by
          have hlt_sq := pow_lt_pow_left₀ hh2 (abs_nonneg h) two_ne_zero
          rw [sq_abs, Real.sq_sqrt (by positivity)] at hlt_sq
          exact hlt_sq
        have hdiv_lt : h ^ 2 / ε ^ 2 < η / 3 := by
          rw [div_lt_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]; linarith
        have hfac : 1 + h / (2 * ε) ≤ 1 := by
          have : h / (2 * ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hhge.le (by positivity)
          linarith
        nlinarith [div_nonneg (sq_nonneg h) (sq_nonneg ε)]
    · have hev : smoothPosApprox ε =ᶠ[𝓝 t] fun x => x - (3 / 2 : ℝ) * ε :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt2) (fun x hx => by
          unfold smoothPosApprox
          rw [if_neg (by linarith [Set.mem_Ioi.mp hx]), if_neg (by linarith [Set.mem_Ioi.mp hx])])
      have hval : smoothPosApproxDeriv ε t = 1 :=
        smoothPosApproxDeriv_eq_one_of_ge hε hgt2.le
      rw [hval]
      exact ((hasDerivAt_id t).sub_const ((3 / 2 : ℝ) * ε)).congr_of_eventuallyEq hev

lemma smoothPosApproxDeriv_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (smoothPosApproxDeriv ε) (smoothPosApproxDeriv2 ε t) t := by
  rcases lt_trichotomy t ε with hlt | heq | hgt
  · have hev : smoothPosApproxDeriv ε =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) (fun x hx => smoothPosApproxDeriv_eq_zero_of_le (le_of_lt hx))
    have hval : smoothPosApproxDeriv2 ε t = 0 := by unfold smoothPosApproxDeriv2; rw [if_pos hlt.le]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · subst t
    have hval : smoothPosApproxDeriv2 ε ε = 0 := by unfold smoothPosApproxDeriv2; rw [if_pos le_rfl]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro η hη
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε (by positivity : (0 : ℝ) < η * ε ^ 2 / 4)))] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh1 : |h| < ε := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : |h| < η * ε ^ 2 / 4 := lt_of_lt_of_le hh (min_le_right _ _)
    rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul]
    simp only [smoothPosApproxDeriv, le_refl, ↓reduceIte, sub_zero]
    by_cases hhle : ε + h ≤ ε
    · rw [if_pos hhle, mul_zero, abs_zero]; exact hη
    · have hhpos : 0 < h := by linarith
      rw [if_neg hhle, if_pos (by linarith [(abs_lt.mp hh1).2])]
      have hid : h⁻¹ * (3 * ((ε + h - ε) / ε) ^ 2 - 2 * ((ε + h - ε) / ε) ^ 3) =
          (h / ε ^ 2) * (3 - 2 * h / ε) := by
        field_simp [hε.ne', hhpos.ne']; ring
      rw [hid, abs_of_nonneg (by
        have : 2 * h / ε ≤ 2 := by rw [div_le_iff₀ hε]; linarith [(abs_lt.mp hh1).2]
        exact mul_nonneg (by positivity) (by linarith))]
      have hlt_h : h < η * ε ^ 2 / 4 := by rwa [abs_of_pos hhpos] at hh2
      have hdiv : h / ε ^ 2 < η / 4 := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]; linarith
      have hfac : 3 - 2 * h / ε ≤ 3 := by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hhpos.le) hε.le]
      nlinarith [div_nonneg hhpos.le (sq_nonneg ε)]
  · rcases lt_trichotomy t (2 * ε) with hlt2 | heq2 | hgt2
    · have hev : smoothPosApproxDeriv ε =ᶠ[𝓝 t]
          fun x => 3 * ((x - ε) / ε) ^ 2 - 2 * ((x - ε) / ε) ^ 3 := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
        unfold smoothPosApproxDeriv
        rw [if_neg (not_le_of_gt hx.1), if_pos hx.2]
      have hs : HasDerivAt (fun x : ℝ => (x - ε) / ε) (1 / ε) t := by
        simpa using ((hasDerivAt_id' t).sub_const ε).div_const ε
      have hd : HasDerivAt (fun x : ℝ => 3 * ((x - ε) / ε) ^ 2 - 2 * ((x - ε) / ε) ^ 3)
          (smoothPosApproxDeriv2 ε t) t := by
        have h1 := ((hs.fun_pow 2).const_mul 3).fun_sub ((hs.fun_pow 3).const_mul 2)
        refine h1.congr_deriv ?_
        unfold smoothPosApproxDeriv2
        rw [if_neg (not_le_of_gt hgt), if_pos hlt2]
        simp only [Nat.reduceSub, Nat.cast_ofNat]
        field_simp [hε.ne']
        ring
      exact hd.congr_of_eventuallyEq hev
    · subst t
      have hval : smoothPosApproxDeriv2 ε (2 * ε) = 0 := by
        unfold smoothPosApproxDeriv2; rw [if_neg (by linarith), if_neg (lt_irrefl _)]
      rw [hval, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
      intro η hη
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε (by positivity : (0 : ℝ) < η * ε ^ 2 / 4)))] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have hh1 : |h| < ε := lt_of_lt_of_le hh (min_le_left _ _)
      have hh2 : |h| < η * ε ^ 2 / 4 := lt_of_lt_of_le hh (min_le_right _ _)
      rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul]
      have hbase : smoothPosApproxDeriv ε (2 * ε) = 1 := smoothPosApproxDeriv_eq_one_of_ge hε le_rfl
      by_cases hhge : 0 ≤ h
      · rw [smoothPosApproxDeriv_eq_one_of_ge hε (by linarith), hbase, sub_self, mul_zero, abs_zero]
        exact hη
      · push_neg at hhge
        have hgt_e : ε < 2 * ε + h := by linarith [(abs_lt.mp hh1).1]
        have hval2 : smoothPosApproxDeriv ε (2 * ε + h) =
            3 * ((2 * ε + h - ε) / ε) ^ 2 - 2 * ((2 * ε + h - ε) / ε) ^ 3 := by
          unfold smoothPosApproxDeriv
          rw [if_neg (not_le_of_gt hgt_e), if_pos (by linarith)]
        rw [hval2, hbase]
        have hid : h⁻¹ * (3 * ((2 * ε + h - ε) / ε) ^ 2 - 2 * ((2 * ε + h - ε) / ε) ^ 3 - 1) =
            ((-h) / ε ^ 2) * (3 + 2 * h / ε) := by
          field_simp [hε.ne', hhge.ne]; ring
        rw [hid, abs_of_nonneg (by
          have : -2 ≤ 2 * h / ε := by
            rw [le_div_iff₀ hε]; linarith [(abs_lt.mp hh1).1]
          exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (by linarith))]
        have hlt_h : -h < η * ε ^ 2 / 4 := by rwa [abs_of_neg hhge] at hh2
        have hdiv : (-h) / ε ^ 2 < η / 4 := by
          rw [div_lt_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]; linarith
        have hfac : 3 + 2 * h / ε ≤ 3 := by
          have : 2 * h / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
          linarith
        nlinarith [div_nonneg (neg_nonneg.mpr hhge.le) (sq_nonneg ε)]
    · have hev : smoothPosApproxDeriv ε =ᶠ[𝓝 t] fun _ => 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt2) (fun x hx => smoothPosApproxDeriv_eq_one_of_ge hε (le_of_lt hx))
      have hval : smoothPosApproxDeriv2 ε t = 0 := by
        unfold smoothPosApproxDeriv2; rw [if_neg (by linarith), if_neg (by linarith)]
      rw [hval]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

lemma smoothPosApproxDeriv2_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (smoothPosApproxDeriv2 ε) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t ε with hlt | heq | hgt
  · have hev : smoothPosApproxDeriv2 ε =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) (fun x hx => by
        unfold smoothPosApproxDeriv2; rw [if_pos (le_of_lt hx)])
    exact continuousAt_const.congr hev.symm
  · subst t
    rw [Metric.continuousAt_iff]
    intro η hη
    refine ⟨min ε (η * ε ^ 2 / 7), lt_min hε (by positivity), fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hx1 : |x - ε| < ε := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x - ε| < η * ε ^ 2 / 7 := lt_of_lt_of_le hx (min_le_right _ _)
    have hbase : smoothPosApproxDeriv2 ε ε = 0 := by unfold smoothPosApproxDeriv2; rw [if_pos le_rfl]
    rw [hbase, sub_zero]
    unfold smoothPosApproxDeriv2
    split_ifs with h1 h2
    · simpa using hη
    · have hs0 : 0 ≤ (x - ε) / ε := div_nonneg (by linarith) hε.le
      have hs1 : (x - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
      rw [abs_of_nonneg (by positivity)]
      have hxm : x - ε < η * ε ^ 2 / 7 := by rwa [abs_of_pos (by linarith)] at hx2
      have hdiv : (x - ε) / ε ^ 2 < η / 7 := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]; linarith
      have hrew : 6 / ε * ((x - ε) / ε) * (1 - (x - ε) / ε) =
          6 * ((x - ε) / ε ^ 2) * (1 - (x - ε) / ε) := by ring
      rw [hrew]
      nlinarith [div_nonneg (by linarith : 0 ≤ x - ε) (sq_nonneg ε)]
    · simpa using hη
  · rcases lt_trichotomy t (2 * ε) with hlt2 | rfl | hgt2
    · have hev : smoothPosApproxDeriv2 ε =ᶠ[𝓝 t]
          fun x => (6 / ε) * ((x - ε) / ε) * (1 - (x - ε) / ε) := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
        unfold smoothPosApproxDeriv2
        rw [if_neg (not_le_of_gt hx.1), if_pos hx.2]
      have hc : Continuous (fun x : ℝ => (6 / ε) * ((x - ε) / ε) * (1 - (x - ε) / ε)) := by fun_prop
      exact hc.continuousAt.congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro η hη
      refine ⟨min ε (η * ε ^ 2 / 7), lt_min hε (by positivity), fun x hx => ?_⟩
      rw [Real.dist_eq] at hx ⊢
      have hx1 : |x - 2 * ε| < ε := lt_of_lt_of_le hx (min_le_left _ _)
      have hx2 : |x - 2 * ε| < η * ε ^ 2 / 7 := lt_of_lt_of_le hx (min_le_right _ _)
      have hbase : smoothPosApproxDeriv2 ε (2 * ε) = 0 := by
        unfold smoothPosApproxDeriv2; rw [if_neg (by linarith), if_neg (lt_irrefl _)]
      rw [hbase, sub_zero]
      unfold smoothPosApproxDeriv2
      split_ifs with h1 h2
      · simpa using hη
      · have hs0 : 0 ≤ (x - ε) / ε := div_nonneg (by linarith) hε.le
        have hs1 : (x - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
        rw [abs_of_nonneg (by positivity)]
        have hxm : 2 * ε - x < η * ε ^ 2 / 7 := by
          have : |x - 2 * ε| = 2 * ε - x := by rw [abs_of_neg (by linarith)]; ring
          linarith
        have hdiv : (2 * ε - x) / ε ^ 2 < η / 7 := by
          rw [div_lt_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]; linarith
        have hrew : 6 / ε * ((x - ε) / ε) * (1 - (x - ε) / ε) =
            6 * ((2 * ε - x) / ε ^ 2) * ((x - ε) / ε) := by
          field_simp [hε.ne']; ring
        rw [hrew]
        nlinarith [div_nonneg (by linarith : 0 ≤ 2 * ε - x) (sq_nonneg ε)]
      · simpa using hη
    · have hev : smoothPosApproxDeriv2 ε =ᶠ[𝓝 t] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt2) (fun x hx => by
          unfold smoothPosApproxDeriv2
          rw [if_neg (by linarith [Set.mem_Ioi.mp hx]), if_neg (by linarith [Set.mem_Ioi.mp hx])])
      exact continuousAt_const.congr hev.symm

lemma smoothPosApprox_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (smoothPosApprox ε) := by
  have hd0 : ContDiff ℝ 0 (smoothPosApproxDeriv2 ε) :=
    contDiff_zero.mpr (smoothPosApproxDeriv2_continuous hε)
  have hd1 : ContDiff ℝ 1 (smoothPosApproxDeriv ε) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (smoothPosApproxDeriv_hasDerivAt hε t).differentiableAt, by simp, ?_⟩
    have heq : deriv (smoothPosApproxDeriv ε) = smoothPosApproxDeriv2 ε :=
      funext (fun t => (smoothPosApproxDeriv_hasDerivAt hε t).deriv)
    rwa [heq]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (smoothPosApprox_hasDerivAt hε t).differentiableAt, by simp, ?_⟩
  have heq : deriv (smoothPosApprox ε) = smoothPosApproxDeriv ε :=
    funext (fun t => (smoothPosApprox_hasDerivAt hε t).deriv)
  rwa [heq]

lemma smoothPosApprox_tendsto (t : ℝ) :
    Tendsto (fun ε : ℝ => smoothPosApprox ε t) (𝓝[>] 0) (𝓝 (max t 0)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun ε : ℝ => max t 0 - 2 * ε) (h := fun _ => max t 0) ?_ tendsto_const_nhds ?_ ?_
  · have h1 : Tendsto (fun ε : ℝ => max t 0 - 2 * ε) (𝓝 (0 : ℝ)) (𝓝 (max t 0 - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
    simpa using h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact smoothPosApprox_ge_sub hε t
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact smoothPosApprox_le_max hε t

lemma smoothPosApproxDeriv_tendsto (t : ℝ) :
    Tendsto (fun ε : ℝ => smoothPosApproxDeriv ε t) (𝓝[>] 0)
      (𝓝 (if 0 < t then (1 : ℝ) else 0)) := by
  by_cases ht : 0 < t
  · rw [if_pos ht]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht)] with ε hε
    exact (smoothPosApproxDeriv_eq_one_of_ge hε.1 (by linarith [hε.2])).symm
  · rw [if_neg ht]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (smoothPosApproxDeriv_eq_zero_of_le (by linarith [not_lt.mp ht, Set.mem_Ioi.mp hε])).symm

/-- Global `C²` subharmonic regularization `w_ε = ψ_ε ∘ w` of an `IsSubharmonicPhase`. -/
def regPhase (ε : ℝ) (w : ℂ → ℝ) (z : ℂ) : ℝ := smoothPosApprox ε (w z)

theorem IsSubharmonicPhase.reg_properties {w : ℂ → ℝ} {z₀ : ℂ} {R ε : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hε : 0 < ε) :
    ContDiffOn ℝ 2 (regPhase ε w) (Metric.ball z₀ R) ∧
    (∀ z ∈ Metric.ball z₀ R, 0 ≤ regPhase ε w z ∧ regPhase ε w z ≤ w z) ∧
    (∀ z ∈ Metric.ball z₀ R,
      gradSqReal (regPhase ε w) z = (smoothPosApproxDeriv ε (w z)) ^ 2 * phaseGradSq w z) ∧
    (∀ z ∈ Metric.ball z₀ R, 0 ≤ laplacianReal (regPhase ε w) z) := by
  have hlt_open : IsOpen {z ∈ Metric.ball z₀ R | w z < ε} := by
    have h1 := hw.continuousOn.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Iio (a := ε))
    convert h1 using 1; ext z; simp
  have hpos_open : IsOpen {z ∈ Metric.ball z₀ R | 0 < w z} := hw.isOpen_pos
  have hcd : ContDiffOn ℝ 2 (regPhase ε w) (Metric.ball z₀ R) := by
    intro z hz
    by_cases hwz : w z < ε
    · have hz_lt : z ∈ {u ∈ Metric.ball z₀ R | w u < ε} := ⟨hz, hwz⟩
      have hev : regPhase ε w =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.eventually_of_mem (hlt_open.mem_nhds hz_lt) (fun u hu => by
          unfold regPhase smoothPosApprox; rw [if_pos (le_of_lt hu.2)])
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hpos : 0 < w z := lt_of_lt_of_le hε (not_lt.mp hwz)
      have hz_pos : z ∈ {u ∈ Metric.ball z₀ R | 0 < w u} := ⟨hz, hpos⟩
      have hw_cd : ContDiffAt ℝ 2 w z := hw.contDiffOn_pos.contDiffAt (hpos_open.mem_nhds hz_pos)
      exact ((smoothPosApprox_contDiff hε).contDiffAt.comp z hw_cd).contDiffWithinAt
  have hbounds : ∀ z ∈ Metric.ball z₀ R, 0 ≤ regPhase ε w z ∧ regPhase ε w z ≤ w z := by
    intro z hz
    refine ⟨smoothPosApprox_nonneg hε (w z), ?_⟩
    have hle := smoothPosApprox_le_max hε (w z)
    rwa [max_eq_left (hw.nonneg z hz)] at hle
  -- Pointwise chain rule for `partialX`, `partialY`, `gradSqReal`, and `laplacianReal`!
  have hpxy_lt : ∀ z ∈ Metric.ball z₀ R, w z < ε →
      partialX (regPhase ε w) z = 0 ∧ partialY (regPhase ε w) z = 0 ∧
      laplacianReal (regPhase ε w) z = 0 := by
    intro z hz hlt
    have hz_lt : z ∈ {u ∈ Metric.ball z₀ R | w u < ε} := ⟨hz, hlt⟩
    have hev : regPhase ε w =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (hlt_open.mem_nhds hz_lt) (fun u hu => by
        unfold regPhase smoothPosApprox; rw [if_pos (le_of_lt hu.2)])
    have hpx_ev : partialX (regPhase ε w) =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (hlt_open.mem_nhds hz_lt) (fun u hu => by
        have hevu : regPhase ε w =ᶠ[𝓝 u] fun _ => 0 :=
          Filter.eventually_of_mem (hlt_open.mem_nhds hu) (fun y hy => by
            unfold regPhase smoothPosApprox; rw [if_pos (le_of_lt hy.2)])
        simp [partialX, hevu.fderiv_eq])
    have hpy_ev : partialY (regPhase ε w) =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (hlt_open.mem_nhds hz_lt) (fun u hu => by
        have hevu : regPhase ε w =ᶠ[𝓝 u] fun _ => 0 :=
          Filter.eventually_of_mem (hlt_open.mem_nhds hu) (fun y hy => by
            unfold regPhase smoothPosApprox; rw [if_pos (le_of_lt hy.2)])
        simp [partialY, hevu.fderiv_eq])
    refine ⟨by simp [partialX, hev.fderiv_eq], by simp [partialY, hev.fderiv_eq], ?_⟩
    simp [laplacianReal, partialX, partialY, hpx_ev.fderiv_eq, hpy_ev.fderiv_eq]
  have hpxy_pos : ∀ z ∈ Metric.ball z₀ R, 0 < w z →
      partialX (regPhase ε w) z = smoothPosApproxDeriv ε (w z) * partialX w z ∧
      partialY (regPhase ε w) z = smoothPosApproxDeriv ε (w z) * partialY w z := by
    intro z hz hpos
    have hw_cd : ContDiffAt ℝ 2 w z := hw.contDiffOn_pos.contDiffAt (hpos_open.mem_nhds ⟨hz, hpos⟩)
    have hw_d : DifferentiableAt ℝ w z := hw_cd.differentiableAt (by norm_num)
    have hcomp := (smoothPosApprox_hasDerivAt hε (w z)).hasFDerivAt.comp z hw_d.hasFDerivAt
    have hfeq := hcomp.fderiv
    constructor
    · change fderiv ℝ (smoothPosApprox ε ∘ w) z 1 = smoothPosApproxDeriv ε (w z) * fderiv ℝ w z 1
      rw [hfeq]; simp [smul_eq_mul, mul_comm]
    · change fderiv ℝ (smoothPosApprox ε ∘ w) z Complex.I = smoothPosApproxDeriv ε (w z) * fderiv ℝ w z Complex.I
      rw [hfeq]; simp [smul_eq_mul, mul_comm]
  have hgrad : ∀ z ∈ Metric.ball z₀ R,
      gradSqReal (regPhase ε w) z = (smoothPosApproxDeriv ε (w z)) ^ 2 * phaseGradSq w z := by
    intro z hz
    by_cases hpos : 0 < w z
    · obtain ⟨hpx, hpy⟩ := hpxy_pos z hz hpos
      rw [gradSqReal, hpx, hpy, phaseGradSq, if_pos hpos, gradSqReal]
      ring
    · have hlt : w z < ε := lt_of_le_of_lt (not_lt.mp hpos) hε
      obtain ⟨hpx, hpy, _⟩ := hpxy_lt z hz hlt
      rw [gradSqReal, hpx, hpy, phaseGradSq, if_neg hpos]
      ring
  have hlap : ∀ z ∈ Metric.ball z₀ R, 0 ≤ laplacianReal (regPhase ε w) z := by
    intro z hz
    by_cases hwz : w z < ε
    · rw [(hpxy_lt z hz hwz).2.2]
    · have hpos : 0 < w z := lt_of_lt_of_le hε (not_lt.mp hwz)
      have hz_pos : z ∈ {u ∈ Metric.ball z₀ R | 0 < w u} := ⟨hz, hpos⟩
      have hw_cd : ContDiffAt ℝ 2 w z := hw.contDiffOn_pos.contDiffAt (hpos_open.mem_nhds hz_pos)
      have hw_d : DifferentiableAt ℝ w z := hw_cd.differentiableAt (by norm_num)
      have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ w) z := hw_cd.fderiv_right (by norm_num)
      have hpx_d : DifferentiableAt ℝ (partialX w) z :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z hfd_cd).differentiableAt (by norm_num)
      have hpy_d : DifferentiableAt ℝ (partialY w) z :=
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z hfd_cd).differentiableAt (by norm_num)
      have hψ'_d := (smoothPosApproxDeriv_hasDerivAt hε (w z)).hasFDerivAt.comp z hw_d.hasFDerivAt
      have hpx_ev : partialX (regPhase ε w) =ᶠ[𝓝 z]
          fun u => smoothPosApproxDeriv ε (w u) * partialX w u :=
        Filter.eventually_of_mem (hpos_open.mem_nhds hz_pos) (fun u hu => (hpxy_pos u hu.1 hu.2).1)
      have hpy_ev : partialY (regPhase ε w) =ᶠ[𝓝 z]
          fun u => smoothPosApproxDeriv ε (w u) * partialY w u :=
        Filter.eventually_of_mem (hpos_open.mem_nhds hz_pos) (fun u hu => (hpxy_pos u hu.1 hu.2).2)
      have hpxx_fd := hψ'_d.mul hpx_d.hasFDerivAt
      have hpyy_fd := hψ'_d.mul hpy_d.hasFDerivAt
      have hpxx : partialX (partialX (regPhase ε w)) z =
          smoothPosApproxDeriv2 ε (w z) * (partialX w z) ^ 2 +
          smoothPosApproxDeriv ε (w z) * partialX (partialX w) z := by
        have h1 : fderiv ℝ (partialX (regPhase ε w)) z =
            fderiv ℝ (smoothPosApproxDeriv ε ∘ w * partialX w) z := hpx_ev.fderiv_eq
        rw [partialX, h1, hpxx_fd.fderiv]
        simp [partialX, smul_eq_mul]
        ring
      have hpyy : partialY (partialY (regPhase ε w)) z =
          smoothPosApproxDeriv2 ε (w z) * (partialY w z) ^ 2 +
          smoothPosApproxDeriv ε (w z) * partialY (partialY w) z := by
        have h1 : fderiv ℝ (partialY (regPhase ε w)) z =
            fderiv ℝ (smoothPosApproxDeriv ε ∘ w * partialY w) z := hpy_ev.fderiv_eq
        rw [partialY, h1, hpyy_fd.fderiv]
        simp [partialY, smul_eq_mul]
        ring
      rw [laplacianReal, hpxx, hpyy]
      have hrew :
          (smoothPosApproxDeriv2 ε (w z) * (partialX w z) ^ 2 +
            smoothPosApproxDeriv ε (w z) * partialX (partialX w) z) +
          (smoothPosApproxDeriv2 ε (w z) * (partialY w z) ^ 2 +
            smoothPosApproxDeriv ε (w z) * partialY (partialY w) z) =
          smoothPosApproxDeriv2 ε (w z) * gradSqReal w z +
          smoothPosApproxDeriv ε (w z) * laplacianReal w z := by
        unfold gradSqReal laplacianReal; ring
      rw [hrew]
      exact add_nonneg
        (mul_nonneg (smoothPosApproxDeriv2_nonneg hε _) (gradSqReal_nonneg w z))
        (mul_nonneg (smoothPosApproxDeriv_bounds hε _).1 (hw.laplacian_nonneg_pos z hz hpos))
  exact ⟨hcd, hbounds, hgrad, hlap⟩

/-! ### Part 3: Classical `C²` Polar Green Identities and Polar Area Formula -/

/-- Fubini swap for a continuous real function on a compact rectangle `[a, b] × [c, d]`. -/
lemma intervalIntegral_swap_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
    exact (hF.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact MeasureTheory.integral_integral_swap hint

/-- Polar area identity on a disc `B(z₀, r)` for a continuous real function on `closedBall z₀ r`. -/
theorem integral_ball_eq_polar (z₀ : ℂ) {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.closedBall z₀ r)) :
    ∫ z in Metric.ball z₀ r, g z =
      ∫ ρ in (0 : ℝ)..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  -- Shift center to `0`: `∫_{B(z₀, r)} g z = ∫_{B(0, r)} g(z₀ + w)`.
  have hshift : ∫ z in Metric.ball z₀ r, g z =
      ∫ w, (Metric.ball (0 : ℂ) r).indicator (fun w => g (z₀ + w)) w := by
    rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
    have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (f := fun w => (Metric.ball z₀ r).indicator g w) z₀
    rw [← h1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Metric.ball (0 : ℂ) r
    · have hw' : z₀ + w ∈ Metric.ball z₀ r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      rw [Set.indicator_of_mem hw]; dsimp only; rw [Set.indicator_of_mem hw']
    · have hw' : z₀ + w ∉ Metric.ball z₀ r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      rw [Set.indicator_of_notMem hw]; dsimp only; rw [Set.indicator_of_notMem hw']
  rw [hshift, ← Complex.integral_comp_polarCoord_symm]
  rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from Complex.polarCoord_target]
  -- Indicator restricts `Ioi 0` to `Ioo 0 r` since `‖polarCoord.symm (ρ, θ)‖ = ρ` for `ρ > 0`.
  let G : ℝ × ℝ → ℝ := fun p => p.1 * g (z₀ + Complex.polarCoord.symm p)
  have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (Metric.ball (0 : ℂ) r).indicator (fun w => g (z₀ + w)) (Complex.polarCoord.symm p) =
      ∫ p in Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi, G p := by
    rw [← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ⟨ρ, θ⟩ => ?_)
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · by_cases hρ0 : 0 < ρ
      · by_cases hρr : ρ < r
        · have hmem1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
          have hmem2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρr⟩, hθ⟩
          have hball : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) r := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]
            exact hρr
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, Set.indicator_of_mem hball,
            smul_eq_mul]
        · have hmem1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
          have hmem2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi :=
            fun h => hρr h.1.2
          have hball : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) r := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]
            exact hρr
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2, Set.indicator_of_notMem hball,
            smul_zero]
      · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1
        have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
      have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hcongr]
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hmap : Continuous (fun p : ℝ × ℝ => z₀ + Complex.polarCoord.symm p) := by
      have : (fun p : ℝ × ℝ => z₀ + Complex.polarCoord.symm p) =
          fun p => z₀ + (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) := by
        ext ⟨ρ, θ⟩; simp [Complex.polarCoord_symm_apply]
      rw [this]; fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + Complex.polarCoord.symm p)
        (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) (Metric.closedBall z₀ r) := by
      rintro ⟨ρ, θ⟩ ⟨⟨hρ0, hρr⟩, _⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        Complex.norm_polarCoord_symm, abs_of_nonneg hρ0]
      exact hρr
    exact continuous_fst.continuousOn.mul (hg.comp hmap.continuousOn hmaps)
  have hG_int : IntegrableOn G (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi) volume :=
    (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  simp only [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hr.le,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
  dsimp [G]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ => g (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (2 * Real.pi) := fun θ => by
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
    dsimp only; rw [hexp]
  have heq_symm : ∀ θ : ℝ, Complex.polarCoord.symm (ρ, θ) =
      (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := fun θ => by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp_rw [heq_symm]
  have hper_eq := hper.intervalIntegral_add_eq (-Real.pi) 0
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
  rw [h1, h2] at hper_eq
  exact hper_eq

/-- For a `C²` function `v : ℂ → ℝ` on `B(z₀, R)` and `0 < δ < r < R`, polar integration by parts
    gives both the Laplacian mean-value identity and the Dirichlet energy-flux identity. -/
theorem c2_polar_green_identities {v : ℂ → ℝ} {z₀ : ℂ} {R δ r : ℝ}
    (hv : ContDiffOn ℝ 2 v (Metric.ball z₀ R)) (hδ : 0 < δ) (hδr : δ < r) (hrR : r < R) :
    let u : ℝ → ℝ → ℝ := fun ρ θ => v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    let uρ : ℝ → ℝ → ℝ := fun ρ θ =>
      Real.cos θ * partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
      Real.sin θ * partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (∫ ρ in δ..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      r * (∫ θ in (0 : ℝ)..(2 * Real.pi), uρ r θ) -
      δ * (∫ θ in (0 : ℝ)..(2 * Real.pi), uρ δ θ) ∧
    (∫ ρ in δ..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
         v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
           laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
      r * (∫ θ in (0 : ℝ)..(2 * Real.pi), u r θ * uρ r θ) -
      δ * (∫ θ in (0 : ℝ)..(2 * Real.pi), u δ θ * uρ δ θ) := by
  intro u uρ
  -- Extract regularity of `v`, `vx`, `vy`, `vxx`, `vxy`, `vyx`, `vyy` on `B(z₀, R)`.
  have hv_diff : ∀ z ∈ Metric.ball z₀ R, DifferentiableAt ℝ v z := fun z hz =>
    (hv.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ v) (Metric.ball z₀ R) := fun z hz =>
    ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
  have hvx_cd : ContDiffOn ℝ 1 (partialX v) (Metric.ball z₀ R) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd
  have hvy_cd : ContDiffOn ℝ 1 (partialY v) (Metric.ball z₀ R) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd
  have hvx_diff : ∀ z ∈ Metric.ball z₀ R, DifferentiableAt ℝ (partialX v) z := fun z hz =>
    (hvx_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hvy_diff : ∀ z ∈ Metric.ball z₀ R, DifferentiableAt ℝ (partialY v) z := fun z hz =>
    (hvy_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hvxx_cont : ContinuousOn (partialX (partialX v)) (Metric.ball z₀ R) := by
    intro z hz
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ (partialX v)) z :=
      (hvx_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
  have hvxy_cont : ContinuousOn (partialY (partialX v)) (Metric.ball z₀ R) := by
    intro z hz
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ (partialX v)) z :=
      (hvx_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
  have hvyx_cont : ContinuousOn (partialX (partialY v)) (Metric.ball z₀ R) := by
    intro z hz
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ (partialY v)) z :=
      (hvy_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
  have hvyy_cont : ContinuousOn (partialY (partialY v)) (Metric.ball z₀ R) := by
    intro z hz
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ (partialY v)) z :=
      (hvy_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
  have hmap_ball : ∀ ρ ∈ Set.Icc δ r, ∀ θ : ℝ,
      z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
    intro ρ hρ θ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hδ hρ.1
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact lt_of_le_of_lt hρ.2 hrR
  have hmap_cont : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
    fun_prop
  have hmaps_rect : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
      (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) :=
    fun p hp => hmap_ball p.1 hp.1 p.2
  -- Define `v_θ_unit(ρ, θ) := -sin θ * vx + cos θ * vy` (`= u_θ / ρ`).
  let wθ : ℝ → ℝ → ℝ := fun ρ θ =>
    -Real.sin θ * partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
    Real.cos θ * partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let A : ℝ → ℝ → ℝ := fun ρ θ =>
    let z := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    uρ ρ θ + ρ * (Real.cos θ * (Real.cos θ * partialX (partialX v) z + Real.sin θ * partialY (partialX v) z) +
                  Real.sin θ * (Real.cos θ * partialX (partialY v) z + Real.sin θ * partialY (partialY v) z))
  let B : ℝ → ℝ → ℝ := fun ρ θ =>
    let z := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I);
    -uρ ρ θ + ρ * (-Real.sin θ * (-Real.sin θ * partialX (partialX v) z + Real.cos θ * partialY (partialX v) z) +
                   Real.cos θ * (-Real.sin θ * partialX (partialY v) z + Real.cos θ * partialY (partialY v) z))
  -- Exact algebraic cancellation `A + B = ρ * Δv` (mixed partials cancel without Schwarz symmetry!).
  have hAB : ∀ ρ θ : ℝ,
      A ρ θ + B ρ θ = ρ * laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro ρ θ
    dsimp [A, B, uρ, laplacianReal]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination
      ρ * partialX (partialX v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * hcs +
      ρ * partialY (partialY v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * hcs
  -- Derivatives `∂_ρ (ρ u_ρ) = A` and `∂_θ w_θ = B`.
  have hA_deriv : ∀ ρ ∈ Set.Icc δ r, ∀ θ : ℝ,
      HasDerivAt (fun s : ℝ => s * uρ s θ) (A ρ θ) ρ := by
    intro ρ hρ θ
    have hz := hmap_ball ρ hρ θ
    have hdx := hasDerivAt_polar_radial (hvx_diff _ hz)
    have hdy := hasDerivAt_polar_radial (hvy_diff _ hz)
    have huρ_d : HasDerivAt (fun s : ℝ => uρ s θ)
        (Real.cos θ * (Real.cos θ * partialX (partialX v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                       Real.sin θ * partialY (partialX v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
         Real.sin θ * (Real.cos θ * partialX (partialY v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                       Real.sin θ * partialY (partialY v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) ρ :=
      (hdx.const_mul (Real.cos θ)).add (hdy.const_mul (Real.sin θ))
    have hmul := (hasDerivAt_id ρ).mul huρ_d
    refine hmul.congr_deriv ?_
    dsimp [A]; ring
  have hB_deriv : ∀ ρ ∈ Set.Icc δ r, ∀ θ : ℝ,
      HasDerivAt (fun φ : ℝ => wθ ρ φ) (B ρ θ) θ := by
    intro ρ hρ θ
    have hz := hmap_ball ρ hρ θ
    have hdx := hasDerivAt_polar_angular (hvx_diff _ hz)
    have hdy := hasDerivAt_polar_angular (hvy_diff _ hz)
    have h1 := ((Real.hasDerivAt_sin θ).neg).mul hdx
    have h2 := (Real.hasDerivAt_cos θ).mul hdy
    refine (h1.add h2).congr_deriv ?_
    dsimp [B, uρ]; ring
  -- Continuity of `A`, `B`, `u`, `uρ`, `wθ` on `[δ, r] × [0, 2π]`.
  have hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    hv.continuousOn.comp hmap_cont.continuousOn hmaps_rect
  have hvx_c := hvx_cd.continuousOn.comp hmap_cont.continuousOn hmaps_rect
  have hvy_c := hvy_cd.continuousOn.comp hmap_cont.continuousOn hmaps_rect
  have hvxx_c := hvxx_cont.comp hmap_cont.continuousOn hmaps_rect
  have hvxy_c := hvxy_cont.comp hmap_cont.continuousOn hmaps_rect
  have hvyx_c := hvyx_cont.comp hmap_cont.continuousOn hmaps_rect
  have hvyy_c := hvyy_cont.comp hmap_cont.continuousOn hmaps_rect
  have hcos_c : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hsin_c : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have huρ_cont : ContinuousOn (Function.uncurry uρ) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (hcos_c.mul hvx_c).add (hsin_c.mul hvy_c)
  have hwθ_cont : ContinuousOn (Function.uncurry wθ) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (hsin_c.neg.mul hvx_c).add (hcos_c.mul hvy_c)
  have hA_cont : ContinuousOn (Function.uncurry A) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    huρ_cont.add (continuous_fst.continuousOn.mul
      ((hcos_c.mul ((hcos_c.mul hvxx_c).add (hsin_c.mul hvxy_c))).add
       (hsin_c.mul ((hcos_c.mul hvyx_c).add (hsin_c.mul hvyy_c)))))
  have hB_cont : ContinuousOn (Function.uncurry B) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    huρ_cont.neg.add (continuous_fst.continuousOn.mul
      ((hsin_c.neg.mul ((hsin_c.neg.mul hvxx_c).add (hcos_c.mul hvxy_c))).add
       (hcos_c.mul ((hsin_c.neg.mul hvyx_c).add (hcos_c.mul hvyy_c)))))
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h2pi_exp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
  -- Part 1: Laplacian identity!
  have hpart1 :
      (∫ ρ in δ..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        r * (∫ θ in (0 : ℝ)..(2 * Real.pi), uρ r θ) -
        δ * (∫ θ in (0 : ℝ)..(2 * Real.pi), uρ δ θ) := by
    have hinner : ∀ ρ ∈ Set.Icc δ r,
        ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), A ρ θ := by
      intro ρ hρ
      rw [← intervalIntegral.integral_const_mul]
      have hB0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), B ρ θ) = 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ _ => hB_deriv ρ hρ θ)
          ((hB_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn)
        rw [hftc]
        simp [wθ, h2pi_exp, Real.sin_two_pi, Real.cos_two_pi]
      have hiA : IntervalIntegrable (fun θ => A ρ θ) volume 0 (2 * Real.pi) :=
        (hA_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hiB : IntervalIntegrable (fun θ => B ρ θ) volume 0 (2 * Real.pi) :=
        (hB_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ρ * laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (A ρ θ + B ρ θ) :=
        intervalIntegral.integral_congr (fun θ _ => (hAB ρ θ).symm)
      rw [hcongr, intervalIntegral.integral_add hiA hiB, hB0, add_zero]
    rw [intervalIntegral.integral_congr (fun ρ hρ => hinner ρ (by rwa [Set.uIcc_of_le hδr.le] at hρ))]
    rw [intervalIntegral_swap_continuous hδr.le h2pi_nn hA_cont]
    have hftc_ρ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (∫ ρ in δ..r, A ρ θ) = r * uρ r θ - δ * uρ δ θ := fun θ hθ =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ρ hρ => hA_deriv ρ (by rwa [Set.uIcc_of_le hδr.le] at hρ) θ)
        ((hA_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun ρ hρ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc hδr.le)
    rw [intervalIntegral.integral_congr (fun θ hθ => hftc_ρ θ (by rwa [Set.uIcc_of_le h2pi_nn] at hθ))]
    have hir : IntervalIntegrable (fun θ => r * uρ r θ) volume 0 (2 * Real.pi) :=
      ((huρ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ => ⟨⟨hδr.le, le_rfl⟩, hθ⟩)).const_mul r).intervalIntegrable_of_Icc h2pi_nn
    have hiδ : IntervalIntegrable (fun θ => δ * uρ δ θ) volume 0 (2 * Real.pi) :=
      ((huρ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ => ⟨⟨le_rfl, hδr.le⟩, hθ⟩)).const_mul δ).intervalIntegrable_of_Icc h2pi_nn
    rw [intervalIntegral.integral_sub hir hiδ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Part 2: Energy-flux identity `ρ (|∇v|² + v Δv) = ∂_ρ (ρ u u_ρ) + ∂_θ (u w_θ)`!
  let P : ℝ → ℝ → ℝ := fun ρ θ => ρ * (uρ ρ θ) ^ 2 + u ρ θ * A ρ θ
  let Q : ℝ → ℝ → ℝ := fun ρ θ => ρ * (wθ ρ θ) ^ 2 + u ρ θ * B ρ θ
  have hPQ : ∀ ρ θ : ℝ,
      P ρ θ + Q ρ θ = ρ * (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
        v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    intro ρ θ
    dsimp [P, Q]
    have hgrad_id := polar_grad_sq_eq θ
      (partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    have hab := hAB ρ θ
    dsimp [u, uρ, wθ, gradSqReal] at hgrad_id ⊢
    linear_combination ρ * hgrad_id + u ρ θ * hab
  have hP_deriv : ∀ ρ ∈ Set.Icc δ r, ∀ θ : ℝ,
      HasDerivAt (fun s : ℝ => u s θ * (s * uρ s θ)) (P ρ θ) ρ := by
    intro ρ hρ θ
    have hu_d : HasDerivAt (fun s : ℝ => u s θ) (uρ ρ θ) ρ :=
      hasDerivAt_polar_radial (hv_diff _ (hmap_ball ρ hρ θ))
    have hmul := hu_d.mul (hA_deriv ρ hρ θ)
    refine hmul.congr_deriv ?_
    dsimp [P]; ring
  have hQ_deriv : ∀ ρ ∈ Set.Icc δ r, ∀ θ : ℝ,
      HasDerivAt (fun φ : ℝ => u ρ φ * wθ ρ φ) (Q ρ θ) θ := by
    intro ρ hρ θ
    have hu_d : HasDerivAt (fun φ : ℝ => u ρ φ) (ρ * wθ ρ θ) θ :=
      hasDerivAt_polar_angular (hv_diff _ (hmap_ball ρ hρ θ))
    have hmul := hu_d.mul (hB_deriv ρ hρ θ)
    refine hmul.congr_deriv ?_
    dsimp [Q]; ring
  have hP_cont : ContinuousOn (Function.uncurry P) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    change ContinuousOn (fun p : ℝ × ℝ => p.1 * (uρ p.1 p.2) ^ 2 + u p.1 p.2 * A p.1 p.2) _
    exact (continuous_fst.continuousOn.mul (huρ_cont.pow 2)).add (hu_cont.mul hA_cont)
  have hQ_cont : ContinuousOn (Function.uncurry Q) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    change ContinuousOn (fun p : ℝ × ℝ => p.1 * (wθ p.1 p.2) ^ 2 + u p.1 p.2 * B p.1 p.2) _
    exact (continuous_fst.continuousOn.mul (hwθ_cont.pow 2)).add (hu_cont.mul hB_cont)
  have hpart2 :
      (∫ ρ in δ..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
           v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
             laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        r * (∫ θ in (0 : ℝ)..(2 * Real.pi), u r θ * uρ r θ) -
        δ * (∫ θ in (0 : ℝ)..(2 * Real.pi), u δ θ * uρ δ θ) := by
    have hinner : ∀ ρ ∈ Set.Icc δ r,
        ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
           v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
             laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), P ρ θ := by
      intro ρ hρ
      rw [← intervalIntegral.integral_const_mul]
      have hQ0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Q ρ θ) = 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ _ => hQ_deriv ρ hρ θ)
          ((hQ_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn)
        rw [hftc]
        simp [u, wθ, h2pi_exp, Real.sin_two_pi, Real.cos_two_pi]
      have hiP : IntervalIntegrable (fun θ => P ρ θ) volume 0 (2 * Real.pi) :=
        (hP_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hiQ : IntervalIntegrable (fun θ => Q ρ θ) volume 0 (2 * Real.pi) :=
        (hQ_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ρ * (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (P ρ θ + Q ρ θ) :=
        intervalIntegral.integral_congr (fun θ _ => (hPQ ρ θ).symm)
      rw [hcongr, intervalIntegral.integral_add hiP hiQ, hQ0, add_zero]
    rw [intervalIntegral.integral_congr (fun ρ hρ => hinner ρ (by rwa [Set.uIcc_of_le hδr.le] at hρ))]
    rw [intervalIntegral_swap_continuous hδr.le h2pi_nn hP_cont]
    have hftc_ρ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (∫ ρ in δ..r, P ρ θ) = r * (u r θ * uρ r θ) - δ * (u δ θ * uρ δ θ) := fun θ hθ => by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ρ hρ => hP_deriv ρ (by rwa [Set.uIcc_of_le hδr.le] at hρ) θ)
        ((hP_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun ρ hρ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc hδr.le)
      linarith
    rw [intervalIntegral.integral_congr (fun θ hθ => hftc_ρ θ (by rwa [Set.uIcc_of_le h2pi_nn] at hθ))]
    have hir : IntervalIntegrable (fun θ => r * (u r θ * uρ r θ)) volume 0 (2 * Real.pi) :=
      (((hu_cont.mul huρ_cont).comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ => ⟨⟨hδr.le, le_rfl⟩, hθ⟩)).const_mul r).intervalIntegrable_of_Icc h2pi_nn
    have hiδ : IntervalIntegrable (fun θ => δ * (u δ θ * uρ δ θ)) volume 0 (2 * Real.pi) :=
      (((hu_cont.mul huρ_cont).comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ => ⟨⟨le_rfl, hδr.le⟩, hθ⟩)).const_mul δ).intervalIntegrable_of_Icc h2pi_nn
    rw [intervalIntegral.integral_sub hir hiδ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact ⟨hpart1, hpart2⟩

/-- For any nonnegative `C²` subharmonic `v` on `B(z₀, R)`:
    (1) `circleMean v z₀ r ≥ v z₀` for all `r ∈ (0, R)`;
    (2) `dirichletEnergy v z₀ r ≤ r * ∫₀^{2π} (v * ∂_r v)(z₀ + r e^{iθ}) dθ`;
    (3) `circleMeanSq v z₀ r₂ - circleMeanSq v z₀ r₁ = ∫_{r₁}^{r₂} 2 (∫₀^{2π} v ∂_r v dθ) dρ`;
    (4) `HasDerivAt (dirichletEnergy v z₀) (circleEnergyDensity v z₀ r) r` for all `r ∈ (0, R)`. -/
theorem c2_subharmonic_core_bounds {v : ℂ → ℝ} {z₀ : ℂ} {R : ℝ}
    (hv : ContDiffOn ℝ 2 v (Metric.ball z₀ R))
    (hnn : ∀ z ∈ Metric.ball z₀ R, 0 ≤ v z)
    (hlap : ∀ z ∈ Metric.ball z₀ R, 0 ≤ laplacianReal v z) :
    let uρ : ℝ → ℝ → ℝ := fun ρ θ =>
      Real.cos θ * partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
      Real.sin θ * partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (∀ r, 0 < r → r < R → v z₀ ≤ circleMean v z₀ r) ∧
    (∀ r, 0 < r → r < R →
      dirichletEnergy v z₀ r ≤ r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ) ∧
    (∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → r₂ < R →
      circleMeanSq v z₀ r₂ - circleMeanSq v z₀ r₁ =
        ∫ ρ in r₁..r₂, 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ ρ θ) ∧
    (∀ r, 0 < r → r < R →
      HasDerivAt (fun s => dirichletEnergy v z₀ s) (circleEnergyDensity v z₀ r) r) := by
  intro uρ
  have hv_diff : ∀ z ∈ Metric.ball z₀ R, DifferentiableAt ℝ v z := fun z hz =>
    (hv.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ v) (Metric.ball z₀ R) := fun z hz =>
    ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
  have hvx_cont : ContinuousOn (partialX v) (Metric.ball z₀ R) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hvy_cont : ContinuousOn (partialY v) (Metric.ball z₀ R) :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hgrad_cont : ContinuousOn (gradSqReal v) (Metric.ball z₀ R) :=
    (hvx_cont.pow 2).add (hvy_cont.pow 2)
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- Key observation: for `v ≥ 0` and `C²`, `phaseGradSq v z = gradSqReal v z` everywhere on `B(z₀, R)`!
  -- Because at any `z ∈ B(z₀, R)` with `v z = 0`, `z` is a local minimum so `fderiv ℝ v z = 0`!
  have hphase_eq : ∀ z ∈ Metric.ball z₀ R, phaseGradSq v z = gradSqReal v z := by
    intro z hz
    unfold phaseGradSq
    split_ifs with hpos
    · rfl
    · have hvz0 : v z = 0 := le_antisymm (not_lt.mp hpos) (hnn z hz)
      have hmin : IsLocalMin v z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        rw [hvz0]; exact hnn w hw
      have hfd0 : fderiv ℝ v z = 0 := hmin.fderiv_eq_zero
      simp [gradSqReal, partialX, partialY, hfd0]
  -- Helper: `circleEnergyDensity v z₀` is continuous on `[0, r]` for any `0 < r < R`.
  have he_cont : ∀ r, 0 < r → r < R → ContinuousOn (circleEnergyDensity v z₀) (Set.Icc 0 r) := by
    intro r hr0 hrR
    have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
      fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨hρ0, hρr⟩, _⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ0, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt hρr hrR
    have hg_c : ContinuousOn (fun p : ℝ × ℝ => gradSqReal v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (Set.Icc 0 r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      hgrad_cont.comp hmap.continuousOn hmaps
    have hparam_cont : ContinuousOn
        (fun ρ : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (Set.Icc 0 r) := by
      intro ρ hρ
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      -- Uniform continuity on compact `[0, r] × [0, 2π]`!
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_c
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δu, hδu, hbound⟩ := huc (η / (4 * Real.pi)) (by positivity)
      refine ⟨δu, hδu, fun ρ' hρ' hdist => ?_⟩
      rw [Real.dist_eq]
      have hi1 : IntervalIntegrable
          (fun θ => gradSqReal v (z₀ + (ρ' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          volume 0 (2 * Real.pi) :=
        (hg_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hρ', hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hi2 : IntervalIntegrable
          (fun θ => gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          volume 0 (2 * Real.pi) :=
        (hg_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_nn (f := fun θ =>
        gradSqReal v (z₀ + (ρ' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
        gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          |gradSqReal v (z₀ + (ρ' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
           gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| ≤ η / (4 * Real.pi) := by
        intro θ hθ
        have hd_pair : dist (ρ', θ) (ρ, θ) < δu := by
          simpa [Prod.dist_eq] using hdist
        exact (hbound (ρ', θ) ⟨hρ', hθ⟩ (ρ, θ) ⟨hρ, hθ⟩ hd_pair).le
      have hmono := intervalIntegral.integral_mono_on h2pi_nn (hi1.sub hi2).abs
        (intervalIntegrable_const (μ := volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      have hmul : 2 * Real.pi * (η / (4 * Real.pi)) = η / 2 := by
        field_simp [Real.pi_pos.ne']; ring
      linarith
    have hprod := continuousOn_id.mul hparam_cont
    refine hprod.congr (fun ρ hρ => ?_)
    unfold circleEnergyDensity
    congr 1
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    exact hphase_eq _ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt hρ.2 hrR)
  -- Helper: `∫₀^{2π} u_ρ(ρ, θ) dθ ≥ 0` for all `ρ ∈ (0, R)`!
  have hrad_int_nonneg : ∀ ρ, 0 < ρ → ρ < R →
      0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ := by
    intro ρ hρ0 hρR
    -- By `c2_polar_green_identities` on `[δ, ρ]`, `ρ ∫ u_ρ(ρ) - δ ∫ u_ρ(δ) = ∫_δ^ρ s ∫ Δv ≥ 0`!
    -- Bound `|∫ u_ρ(δ)| ≤ M` on `closedBall z₀ ρ` and let `δ ↓ 0`!
    have hcomp : IsCompact (Metric.closedBall z₀ ρ) := isCompact_closedBall z₀ ρ
    have hcsub : Metric.closedBall z₀ ρ ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hρR
    obtain ⟨Mx, hMx⟩ := hcomp.exists_bound_of_continuousOn (hvx_cont.mono hcsub)
    obtain ⟨My, hMy⟩ := hcomp.exists_bound_of_continuousOn (hvy_cont.mono hcsub)
    set M : ℝ := max Mx 0 + max My 0
    have hM_nn : 0 ≤ M := by positivity
    have hbound_δ : ∀ δ, 0 < δ → δ < ρ →
        -(2 * Real.pi * M * δ) ≤ ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ := by
      intro δ hδ0 hδρ
      have hgreen := (c2_polar_green_identities hv hδ0 hδρ hρR).1
      have hlap_nn : 0 ≤ ∫ s in δ..ρ, s * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          laplacianReal v (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        refine intervalIntegral.integral_nonneg hδρ.le (fun s hs => ?_)
        refine mul_nonneg (le_trans hδ0.le hs.1) ?_
        refine intervalIntegral.integral_nonneg h2pi_nn (fun θ _ => hlap _ ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_trans hδ0.le hs.1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt hs.2 hρR
      have huρ_δ_le : |∫ θ in (0 : ℝ)..(2 * Real.pi), uρ δ θ| ≤ 2 * Real.pi * M := by
        have hcont_δ : ContinuousOn (fun θ => uρ δ θ) (Set.Icc 0 (2 * Real.pi)) := by
          have hmaps : MapsTo (fun θ : ℝ => z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact lt_trans hδρ hρR
          have hcurve : Continuous (fun θ : ℝ => z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            fun_prop
          exact (Real.continuous_cos.continuousOn.mul (hvx_cont.comp hcurve.continuousOn hmaps)).add
            (Real.continuous_sin.continuousOn.mul (hvy_cont.comp hcurve.continuousOn hmaps))
        have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_nn (f := fun θ => uρ δ θ)
        have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |uρ δ θ| ≤ M := by
          intro θ _
          set z : ℂ := z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hz_cb : z ∈ Metric.closedBall z₀ ρ := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hδρ.le
          have h1 := (Real.norm_eq_abs _).symm ▸ hMx z hz_cb
          have h2 := (Real.norm_eq_abs _).symm ▸ hMy z hz_cb
          have h3 : |uρ δ θ| ≤ |Real.cos θ| * |partialX v z| + |Real.sin θ| * |partialY v z| := by
            dsimp [uρ, z]
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          have hcos1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
          have hsin1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
          have h4 : |Real.cos θ| * |partialX v z| ≤ max Mx 0 :=
            (mul_le_mul hcos1 (h1.trans (le_max_left _ _)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          have h5 : |Real.sin θ| * |partialY v z| ≤ max My 0 :=
            (mul_le_mul hsin1 (h2.trans (le_max_left _ _)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          linarith
        have hmono := intervalIntegral.integral_mono_on h2pi_nn
          (hcont_δ.intervalIntegrable_of_Icc h2pi_nn).abs (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        linarith
      have hδ_le := (abs_le.mp huρ_δ_le).1
      nlinarith
    have hρ_mul_nn : 0 ≤ ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ := by
      by_contra hlt
      push_neg at hlt
      set val : ℝ := -(ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ)
      have hval : 0 < val := by linarith
      set δ : ℝ := min (ρ / 2) (val / (4 * Real.pi * M + 1))
      have hδ0 : 0 < δ := lt_min (half_pos hρ0) (by positivity)
      have hδρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ0)
      have h1 := hbound_δ δ hδ0 hδρ
      have h2 : δ ≤ val / (4 * Real.pi * M + 1) := min_le_right _ _
      have h3 : 2 * Real.pi * M * δ < val := by
        have hmul : δ * (4 * Real.pi * M + 1) ≤ val :=
          (le_div_iff₀ (by positivity)).mp h2
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * M) hδ0.le]
      linarith
    exact nonneg_of_mul_nonneg_right hρ_mul_nn hρ0
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `v z₀ ≤ circleMean v z₀ r`:
    intro r hr0 hrR
    -- For any `0 < δ < r`, `circleMean v z₀ r - circleMean v z₀ δ = (2π)⁻¹ ∫_δ^r (∫ u_ρ) ≥ 0`,
    -- and `circleMean v z₀ δ → v z₀` as `δ ↓ 0`!
    have hdiff_nn : ∀ δ, 0 < δ → δ < r → circleMean v z₀ δ ≤ circleMean v z₀ r := by
      intro δ hδ0 hδr
      have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
        fun_prop
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
        rintro ⟨ρ, θ⟩ ⟨⟨hρ1, hρ2⟩, _⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_trans hδ0.le hρ1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt hρ2 hrR
      have huρ_cont : ContinuousOn (Function.uncurry uρ) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        ((Real.continuous_cos.comp continuous_snd).continuousOn.mul
          (hvx_cont.comp hmap.continuousOn hmaps)).add
        ((Real.continuous_sin.comp continuous_snd).continuousOn.mul
          (hvy_cont.comp hmap.continuousOn hmaps))
      have hv_cont_r : ContinuousOn (fun θ : ℝ => v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Set.Icc 0 (2 * Real.pi)) :=
        hv.continuousOn.comp (by fun_prop) (fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR)
      have hv_cont_δ : ContinuousOn (fun θ : ℝ => v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Set.Icc 0 (2 * Real.pi)) :=
        hv.continuousOn.comp (by fun_prop) (fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_trans hδr hrR)
      have hsub : (∫ θ in (0 : ℝ)..(2 * Real.pi), v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi), v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          ∫ ρ in δ..r, ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ := by
        rw [← intervalIntegral.integral_sub
          (hv_cont_r.intervalIntegrable_of_Icc h2pi_nn)
          (hv_cont_δ.intervalIntegrable_of_Icc h2pi_nn)]
        rw [intervalIntegral_swap_continuous hδr.le h2pi_nn huρ_cont]
        refine intervalIntegral.integral_congr (fun θ hθ => ?_)
        rw [Set.uIcc_of_le h2pi_nn] at hθ
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun ρ hρ => hasDerivAt_polar_radial (hv_diff _ (hmaps (x := (ρ, θ)) ⟨Set.uIcc_of_le hδr.le ▸ hρ, hθ⟩)))
          ((huρ_cont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun ρ hρ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc hδr.le)
      have hnn_int : 0 ≤ ∫ ρ in δ..r, ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ :=
        intervalIntegral.integral_nonneg hδr.le (fun ρ hρ =>
          hrad_int_nonneg ρ (lt_of_lt_of_le hδ0 hρ.1) (lt_of_le_of_lt hρ.2 hrR))
      unfold circleMean
      have hinv : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
      nlinarith
    -- Pass `δ ↓ 0` using continuity of `v` at `z₀`:
    have hv_c0 : ContinuousAt v z₀ := hv.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_trans hr0 hrR)))
    by_contra hlt
    push_neg at hlt
    set η : ℝ := (v z₀ - circleMean v z₀ r) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp hv_c0 η hη
    set δ : ℝ := min (r / 2) (δ0 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr0) (half_pos hδ0_pos)
    have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
    have hδ_lt_δ0 : δ < δ0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ0_pos)
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        v z₀ - η ≤ v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      intro θ _
      have hd : dist (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) z₀ < δ0 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hδ_lt_δ0
      have h1 := hδ0 hd
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hv_cont_δ : ContinuousOn (fun θ : ℝ => v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (Set.Icc 0 (2 * Real.pi)) :=
      hv.continuousOn.comp (by fun_prop) (fun θ _ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_trans hδ_lt_r hrR)
    have hmono := intervalIntegral.integral_mono_on h2pi_nn (intervalIntegrable_const (μ := volume))
      (hv_cont_δ.intervalIntegrable_of_Icc h2pi_nn) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hcm_ge : v z₀ - η ≤ circleMean v z₀ δ := by
      unfold circleMean
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
      linarith
    dsimp [η] at hcm_ge
    linarith [hdiff_nn δ hδ_pos hδ_lt_r]
  · -- (2) `dirichletEnergy v z₀ r ≤ r * ∫₀^{2π} (v * u_ρ)(r, θ) dθ`!
    intro r hr0 hrR
    have hcomp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
    have hcsub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
    obtain ⟨Mv, hMv⟩ := hcomp.exists_bound_of_continuousOn (hv.continuousOn.mono hcsub)
    obtain ⟨Mx, hMx⟩ := hcomp.exists_bound_of_continuousOn (hvx_cont.mono hcsub)
    obtain ⟨My, hMy⟩ := hcomp.exists_bound_of_continuousOn (hvy_cont.mono hcsub)
    set M : ℝ := (max Mv 0) * (max Mx 0 + max My 0)
    have hM_nn : 0 ≤ M := by positivity
    have he_c := he_cont r hr0 hrR
    -- For every `0 < δ < r`, `∫_δ^r circleEnergyDensity v z₀ ρ dρ ≤ r ∫ v u_ρ - δ ∫ v u_ρ`.
    have hδ_bound : ∀ δ, 0 < δ → δ < r →
        (∫ ρ in δ..r, circleEnergyDensity v z₀ ρ) ≤
          r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ) +
          2 * Real.pi * M * δ := by
      intro δ hδ0 hδr
      have hgreen := (c2_polar_green_identities hv hδ0 hδr hrR).2
      have hle_lap : (∫ ρ in δ..r, circleEnergyDensity v z₀ ρ) ≤
          ∫ ρ in δ..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
               laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        have hint1 : IntervalIntegrable (circleEnergyDensity v z₀) volume δ r :=
          (he_c.mono (fun ρ hρ => ⟨le_trans hδ0.le hρ.1, hρ.2⟩)).intervalIntegrable_of_Icc hδr.le
        -- Continuity of RHS integrand in `ρ`:
        have hint2 : IntervalIntegrable (fun ρ => ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
               laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) volume δ r := by
          -- It's a continuous function on `[δ, r]` since `v` is `C²` on `B(z₀, R)`!
          -- Even simpler: by `hgreen` wait — we just need `IntervalIntegrable`, prove continuity of inner integral or use `ContinuousOn`!
          have hfd_cd' := hfd_cd
          have hvx_cd' : ContDiffOn ℝ 1 (partialX v) (Metric.ball z₀ R) :=
            (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd'
          have hvy_cd' : ContDiffOn ℝ 1 (partialY v) (Metric.ball z₀ R) :=
            (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd'
          have hlap_cont : ContinuousOn (laplacianReal v) (Metric.ball z₀ R) := by
            have hxx : ContinuousOn (partialX (partialX v)) (Metric.ball z₀ R) := fun z hz => by
              have h1 := (hvx_cd'.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 0) (by simp)
              exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
            have hyy : ContinuousOn (partialY (partialY v)) (Metric.ball z₀ R) := fun z hz => by
              have h1 := (hvy_cd'.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 0) (by simp)
              exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
            exact hxx.add hyy
          have hF_cont : ContinuousOn (fun p : ℝ × ℝ =>
              gradSqReal v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
              v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) *
                laplacianReal v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
              (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) := by
            have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
              fun_prop
            have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
                (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
              rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (le_trans hδ0.le h1), Complex.norm_exp_ofReal_mul_I, mul_one]
              exact lt_of_le_of_lt h2 hrR
            exact (hgrad_cont.comp hmap.continuousOn hmaps).add
              ((hv.continuousOn.comp hmap.continuousOn hmaps).mul (hlap_cont.comp hmap.continuousOn hmaps))
          have hint_prod : Integrable (fun p : ℝ × ℝ =>
              p.1 * (gradSqReal v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
                v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) *
                  laplacianReal v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))))
              ((volume.restrict (Set.Ioc δ r)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
            rw [Measure.prod_restrict]
            exact ((continuous_fst.continuousOn.mul hF_cont).integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
          have hint_outer := hint_prod.integral_prod_left
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδr.le]
          refine IntegrableOn.congr_fun hint_outer (fun ρ _ => ?_) measurableSet_Ioc
          rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
        refine intervalIntegral.integral_mono_on hδr.le hint1 hint2 (fun ρ hρ => ?_)
        unfold circleEnergyDensity
        refine mul_le_mul_of_nonneg_left ?_ (le_trans hδ0.le hρ.1)
        have hmap_ρ : MapsTo (fun θ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_trans hδ0.le hρ.1), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_le_of_lt hρ.2 hrR
        have hcurve : Continuous (fun θ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
        have hi_lhs : IntervalIntegrable (fun θ => phaseGradSq v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            volume 0 (2 * Real.pi) := by
          have hc : ContinuousOn (fun θ : ℝ => gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
              (Set.Icc 0 (2 * Real.pi)) := hgrad_cont.comp hcurve.continuousOn hmap_ρ
          exact (hc.congr (fun θ hθ => hphase_eq _ (hmap_ρ hθ))).intervalIntegrable_of_Icc h2pi_nn
        have hi_rhs : IntervalIntegrable (fun θ =>
            gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            volume 0 (2 * Real.pi) := by
          have hxx : ContinuousOn (partialX (partialX v)) (Metric.ball z₀ R) := fun z hz => by
            have h1 := (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).contDiffAt
              (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 0) (by simp)
            exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
          have hyy : ContinuousOn (partialY (partialY v)) (Metric.ball z₀ R) := fun z hz => by
            have h1 := (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).contDiffAt
              (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 0) (by simp)
            exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
          exact ((hgrad_cont.comp hcurve.continuousOn hmap_ρ).add
            ((hv.continuousOn.comp hcurve.continuousOn hmap_ρ).mul
              ((hxx.add hyy).comp hcurve.continuousOn hmap_ρ))).intervalIntegrable_of_Icc h2pi_nn
        refine intervalIntegral.integral_mono_on h2pi_nn hi_lhs hi_rhs (fun θ hθ => ?_)
        rw [hphase_eq _ (hmap_ρ hθ)]
        linarith [mul_nonneg (hnn _ (hmap_ρ hθ)) (hlap _ (hmap_ρ hθ))]
      -- Bound `|∫ v(δ) u_ρ(δ)| ≤ 2π M`:
      have hvu_δ : |∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ δ θ| ≤ 2 * Real.pi * M := by
        have hmap_δ : MapsTo (fun θ : ℝ => z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_trans hδr hrR
        have hcurve : Continuous (fun θ : ℝ => z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
        have hc : ContinuousOn (fun θ : ℝ => v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ δ θ)
            (Set.Icc 0 (2 * Real.pi)) :=
          (hv.continuousOn.comp hcurve.continuousOn hmap_δ).mul
            ((Real.continuous_cos.continuousOn.mul (hvx_cont.comp hcurve.continuousOn hmap_δ)).add
             (Real.continuous_sin.continuousOn.mul (hvy_cont.comp hcurve.continuousOn hmap_δ)))
        have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_nn
          (f := fun θ => v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ δ θ)
        have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            |v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ δ θ| ≤ M := by
          intro θ _
          have hz_cb : z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall z₀ r := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hδr.le
          have h1 : |v _| ≤ max Mv 0 := ((Real.norm_eq_abs _).symm ▸ hMv _ hz_cb).trans (le_max_left _ _)
          have h2 : |partialX v _| ≤ max Mx 0 := ((Real.norm_eq_abs _).symm ▸ hMx _ hz_cb).trans (le_max_left _ _)
          have h3 : |partialY v _| ≤ max My 0 := ((Real.norm_eq_abs _).symm ▸ hMy _ hz_cb).trans (le_max_left _ _)
          have h4 : |uρ δ θ| ≤ max Mx 0 + max My 0 := by
            dsimp [uρ]
            calc |Real.cos θ * partialX v _ + Real.sin θ * partialY v _|
                ≤ |Real.cos θ| * |partialX v _| + |Real.sin θ| * |partialY v _| :=
                  (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
              _ ≤ 1 * max Mx 0 + 1 * max My 0 := add_le_add
                  (mul_le_mul (Real.abs_cos_le_one θ) h2 (abs_nonneg _) zero_le_one)
                  (mul_le_mul (Real.abs_sin_le_one θ) h3 (abs_nonneg _) zero_le_one)
              _ = max Mx 0 + max My 0 := by ring
          rw [abs_mul]
          exact mul_le_mul h1 h4 (abs_nonneg _) (le_max_right _ _)
        have hmono := intervalIntegral.integral_mono_on h2pi_nn
          (hc.intervalIntegrable_of_Icc h2pi_nn).abs (intervalIntegrable_const (μ := volume)) hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        linarith
      have hδ_neg : -(2 * Real.pi * M) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ δ θ := (abs_le.mp hvu_δ).1
      nlinarith
    -- Pass `δ ↓ 0` in `∫_δ^r circleEnergyDensity v z₀ ρ dρ → dirichletEnergy v z₀ r`:
    have hint_0r : IntervalIntegrable (circleEnergyDensity v z₀) volume 0 r :=
      he_c.intervalIntegrable_of_Icc hr0.le
    have hprim_cont : ContinuousOn (fun x => ∫ ρ in (0 : ℝ)..x, circleEnergyDensity v z₀ ρ)
        (Set.uIcc 0 r) :=
      intervalIntegral.continuousOn_primitive_interval' hint_0r left_mem_uIcc
    have hlim_lhs : Tendsto (fun δ : ℝ => ∫ ρ in δ..r, circleEnergyDensity v z₀ ρ)
        (𝓝[>] 0) (𝓝 (dirichletEnergy v z₀ r)) := by
      have ht : Tendsto (fun δ : ℝ => (∫ ρ in (0 : ℝ)..r, circleEnergyDensity v z₀ ρ) -
          (∫ ρ in (0 : ℝ)..δ, circleEnergyDensity v z₀ ρ)) (𝓝[>] 0)
          (𝓝 ((∫ ρ in (0 : ℝ)..r, circleEnergyDensity v z₀ ρ) -
            (∫ ρ in (0 : ℝ)..0, circleEnergyDensity v z₀ ρ))) := by
        refine tendsto_const_nhds.sub ((hprim_cont 0 left_mem_uIcc).tendsto.comp ?_)
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hr0] with δ hδ
        rw [Set.uIcc_of_le hr0.le]
        exact ⟨hδ.1.le, hδ.2.le⟩
      simp only [intervalIntegral.integral_same, sub_zero] at ht
      refine ht.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr0] with δ hδ
      have h1 : IntervalIntegrable (circleEnergyDensity v z₀) volume 0 δ :=
        (he_c.mono (fun ρ hρ => ⟨hρ.1, hρ.2.trans hδ.2.le⟩)).intervalIntegrable_of_Icc hδ.1.le
      have h2 : IntervalIntegrable (circleEnergyDensity v z₀) volume δ r :=
        (he_c.mono (fun ρ hρ => ⟨hδ.1.le.trans hρ.1, hρ.2⟩)).intervalIntegrable_of_Icc hδ.2.le
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hlim_rhs : Tendsto (fun δ : ℝ =>
        r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ) +
        2 * Real.pi * M * δ) (𝓝[>] 0)
        (𝓝 (r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ))) := by
      have h1 : Tendsto (fun δ : ℝ =>
          r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ) +
          2 * Real.pi * M * δ) (𝓝 (0 : ℝ))
          (𝓝 (r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ) +
          2 * Real.pi * M * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      simpa using h1.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr0) (fun δ hδ => hδ_bound δ hδ.1 hδ.2))
  · -- (3) Exact `circleMeanSq` difference formula via Fubini + 1D FTC:
    intro r₁ r₂ hr₁ hr₁₂ hr₂R
    have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
      fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_trans hr₁.le h1), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt h2 hr₂R
    have hF_cont : ContinuousOn (Function.uncurry fun (ρ : ℝ) (θ : ℝ) =>
        2 * (v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ ρ θ))
        (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      continuousOn_const.mul ((hv.continuousOn.comp hmap.continuousOn hmaps).mul
        (((Real.continuous_cos.comp continuous_snd).continuousOn.mul
          (hvx_cont.comp hmap.continuousOn hmaps)).add
         ((Real.continuous_sin.comp continuous_snd).continuousOn.mul
          (hvy_cont.comp hmap.continuousOn hmaps))))
    have hr₂_c : ContinuousOn (fun θ : ℝ => v (z₀ + (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        (Set.Icc 0 (2 * Real.pi)) :=
      ((hv.continuousOn.comp (by fun_prop) (fun θ _ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_trans hr₁.le hr₁₂), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr₂R)).pow 2)
    have hr₁_c : ContinuousOn (fun θ : ℝ => v (z₀ + (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        (Set.Icc 0 (2 * Real.pi)) :=
      ((hv.continuousOn.comp (by fun_prop) (fun θ _ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr₁.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_of_le_of_lt hr₁₂ hr₂R)).pow 2)
    unfold circleMeanSq
    rw [← intervalIntegral.integral_sub (hr₂_c.intervalIntegrable_of_Icc h2pi_nn)
      (hr₁_c.intervalIntegrable_of_Icc h2pi_nn)]
    have hswap := intervalIntegral_swap_continuous hr₁₂ h2pi_nn hF_cont
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [hswap]
    refine intervalIntegral.integral_congr (fun θ hθ => ?_)
    rw [Set.uIcc_of_le h2pi_nn] at hθ
    symm
    have hF_slice : ContinuousOn (fun ρ : ℝ => 2 * (v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ ρ θ)) (Set.Icc r₁ r₂) :=
      hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun ρ hρ => ⟨hρ, hθ⟩)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun ρ : ℝ => v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
      (f' := fun ρ : ℝ => 2 * (v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ ρ θ))
      (fun ρ hρ => by
        have h1 := (hasDerivAt_polar_radial (hv_diff _ (hmaps (x := (ρ, θ)) ⟨Set.uIcc_of_le hr₁₂ ▸ hρ, hθ⟩))).pow 2
        exact h1.congr_deriv (by ring))
      (hF_slice.intervalIntegrable_of_Icc hr₁₂)
  · -- (4) `HasDerivAt (dirichletEnergy v z₀) (circleEnergyDensity v z₀ r) r`:
    intro r hr0 hrR
    set r' : ℝ := (r + R) / 2
    have hr'0 : 0 < r' := by dsimp [r']; linarith
    have hrr' : r < r' := by dsimp [r']; linarith
    have hr'R : r' < R := by dsimp [r']; linarith
    have he_c := he_cont r' hr'0 hr'R
    have hcont_at : ContinuousAt (circleEnergyDensity v z₀) r :=
      he_c.continuousAt (Icc_mem_nhds hr0 hrr')
    have hmeas : StronglyMeasurableAtFilter (circleEnergyDensity v z₀) (𝓝 r) volume :=
      (he_c.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr0, hrr'⟩
    have hint : IntervalIntegrable (circleEnergyDensity v z₀) volume 0 r :=
      (he_c.mono (fun ρ hρ => ⟨hρ.1, hρ.2.trans hrr'.le⟩)).intervalIntegrable_of_Icc hr0.le
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at

/-! ### Part 4: Regularization Limit `ε ↓ 0`, Submean Property, Maximum Principle & Lemma 4.1(a) -/

/-- Dominated convergence helper for `intervalIntegral` along `𝓝[>] (0 : ℝ)`. -/
lemma intervalIntegral_tendsto_of_dominated {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioc a b)))
    (hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Ioc a b, ‖F ε x‖ ≤ B)
    (hlim : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), Tendsto (fun ε => F ε x) (𝓝[>] (0 : ℝ)) (𝓝 (f x))) :
    Tendsto (fun ε => ∫ x in a..b, F ε x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in a..b, f x)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) hmeas ?_
    (integrableOn_const (by simp)) hlim
  filter_upwards [hbound] with ε hε
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hε x hx

lemma IsSubharmonicPhase.reg_tendsto_all {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) :
    Tendsto (fun ε => circleMean (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ)) (𝓝 (circleMean w z₀ r)) ∧
    Tendsto (fun ε => circleMeanSq (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ)) (𝓝 (circleMeanSq w z₀ r)) ∧
    Tendsto (fun ε => circleEnergyDensity (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ))
      (𝓝 (circleEnergyDensity w z₀ r)) ∧
    Tendsto (fun ε => dirichletEnergy (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ))
      (𝓝 (dirichletEnergy w z₀ r)) ∧
    IntervalIntegrable (circleEnergyDensity w z₀) volume 0 r := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcomp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
  have hcsub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
  obtain ⟨Mw, hMw⟩ := hcomp.exists_bound_of_continuousOn (hw.continuousOn.mono hcsub)
  set M : ℝ := max Mw 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  obtain ⟨L, hL0, hL⟩ := hw.grad_bounded r hr0 hrR
  have hz_cb : ∀ ρ ∈ Set.Icc (0 : ℝ) r, ∀ θ : ℝ,
      z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall z₀ r := by
    intro ρ hρ θ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ.2
  have hz_ball : ∀ ρ ∈ Set.Icc (0 : ℝ) r, ∀ θ : ℝ,
      z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R :=
    fun ρ hρ θ => hcsub (hz_cb ρ hρ θ)
  have hcm : Tendsto (fun ε => circleMean (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ)) (𝓝 (circleMean w z₀ r)) := by
    unfold circleMean
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral_tendsto_of_dominated h2pi_nn hM_nn ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcd := (hw.reg_properties hε).1
      have hc : ContinuousOn (fun θ : ℝ => regPhase ε w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Set.Ioc 0 (2 * Real.pi)) :=
        hcd.continuousOn.comp (by fun_prop) (fun θ _ => hz_ball r ⟨hr0.le, le_rfl⟩ θ)
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε hε θ _
      have hb := (hw.reg_properties hε).2.1 _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ)
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      have h1 := hMw _ (hz_cb r ⟨hr0.le, le_rfl⟩ θ)
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.nonneg _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ))] at h1
      exact hb.2.trans (h1.trans (le_max_left _ _))
    · refine Filter.Eventually.of_forall (fun θ => ?_)
      have hnn := hw.nonneg _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ)
      simpa [regPhase, max_eq_left hnn] using
        smoothPosApprox_tendsto (w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
  have hcmsq : Tendsto (fun ε => circleMeanSq (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ))
      (𝓝 (circleMeanSq w z₀ r)) := by
    unfold circleMeanSq
    refine intervalIntegral_tendsto_of_dominated h2pi_nn (sq_nonneg M) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcd := (hw.reg_properties hε).1
      have hc : ContinuousOn (fun θ : ℝ => regPhase ε w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          (Set.Ioc 0 (2 * Real.pi)) :=
        (hcd.continuousOn.comp (by fun_prop) (fun θ _ => hz_ball r ⟨hr0.le, le_rfl⟩ θ)).pow 2
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε hε θ _
      have hb := (hw.reg_properties hε).2.1 _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hMw _ (hz_cb r ⟨hr0.le, le_rfl⟩ θ)
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.nonneg _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ))] at h1
      exact pow_le_pow_left₀ hb.1 (hb.2.trans (h1.trans (le_max_left _ _))) 2
    · refine Filter.Eventually.of_forall (fun θ => ?_)
      have hnn := hw.nonneg _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ)
      have h1 : Tendsto (fun ε => regPhase ε w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (𝓝[>] (0 : ℝ)) (𝓝 (w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
        simpa [regPhase, max_eq_left hnn] using
          smoothPosApprox_tendsto (w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      exact h1.pow 2
  have hced_ρ : ∀ ρ ∈ Set.Icc (0 : ℝ) r,
      Tendsto (fun ε => circleEnergyDensity (regPhase ε w) z₀ ρ) (𝓝[>] (0 : ℝ))
        (𝓝 (circleEnergyDensity w z₀ ρ)) := by
    intro ρ hρ
    unfold circleEnergyDensity
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral_tendsto_of_dominated h2pi_nn (sq_nonneg L) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨hcd, hbounds, hgrad, _⟩ := hw.reg_properties hε
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
        (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
      have hphase_eq : ∀ z ∈ Metric.ball z₀ R, phaseGradSq (regPhase ε w) z = gradSqReal (regPhase ε w) z := by
        intro z hz
        unfold phaseGradSq
        split_ifs with hpos
        · rfl
        · have hv0 : regPhase ε w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
          have hmin : IsLocalMin (regPhase ε w) z := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            rw [hv0]; exact (hbounds u hu).1
          simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      have hc : ContinuousOn (fun θ : ℝ => phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Set.Ioc 0 (2 * Real.pi)) :=
        (hgs_c.congr (fun z hz => hphase_eq z hz)).comp (by fun_prop) (fun θ _ => hz_ball ρ hρ θ)
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε hε θ _
      obtain ⟨_, hbounds, hgrad, _⟩ := hw.reg_properties hε
      have hz := hz_ball ρ hρ θ
      have hz_c := hz_cb ρ hρ θ
      rw [Real.norm_eq_abs, abs_of_nonneg (phaseGradSq_nonneg _ _)]
      have hle_gs : phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
          gradSqReal (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        unfold phaseGradSq; split_ifs
        · exact le_rfl
        · exact gradSqReal_nonneg _ _
      rw [hgrad _ hz] at hle_gs
      have hψ' := smoothPosApproxDeriv_bounds hε (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hpg_le : phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ L ^ 2 := by
        unfold phaseGradSq
        split_ifs with hpos
        · exact hL _ hz_c hpos
        · exact sq_nonneg L
      have hsq1 : smoothPosApproxDeriv ε (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 ≤ 1 := by
        nlinarith [hψ'.1, hψ'.2]
      exact hle_gs.trans ((mul_le_of_le_one_left (phaseGradSq_nonneg _ _) hsq1).trans hpg_le)
    · refine Filter.Eventually.of_forall (fun θ => ?_)
      have hz := hz_ball ρ hρ θ
      have hlim_ψ' := smoothPosApproxDeriv_tendsto (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hlim_prod : Tendsto (fun ε : ℝ =>
          smoothPosApproxDeriv ε (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 *
          phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((if 0 < w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) then (1 : ℝ) else 0) ^ 2 *
            phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
        (hlim_ψ'.pow 2).mul_const _
      have htarget :
          (if 0 < w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) then (1 : ℝ) else 0) ^ 2 *
            phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        unfold phaseGradSq; split_ifs <;> simp
      rw [htarget] at hlim_prod
      refine hlim_prod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨_, hbounds, hgrad, _⟩ := hw.reg_properties hε
      have hphase_eq : phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          gradSqReal (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        unfold phaseGradSq
        split_ifs with hpos
        · rfl
        · have hv0 : regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
            le_antisymm (not_lt.mp hpos) (hbounds _ hz).1
          have hmin : IsLocalMin (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            rw [hv0]; exact (hbounds u hu).1
          simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      rw [hphase_eq, hgrad _ hz]
  -- Continuity of `circleEnergyDensity (regPhase ε w) z₀` on `[0, r]` and bound `≤ 2π r L²`:
  have hced_reg_meas : ∀ ε, 0 < ε →
      AEStronglyMeasurable (circleEnergyDensity (regPhase ε w) z₀) (volume.restrict (Set.Ioc 0 r)) := by
    intro ε hε
    obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
    -- Use `HasDerivAt` from `c2_subharmonic_core_bounds` or `ContinuousOn` on `(0, r)`!
    have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
      ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
    have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
      (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
      (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
    have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun p hp => hz_ball p.1 hp.1 p.2
    have hF_c : ContinuousOn (fun p : ℝ × ℝ =>
        p.1 * gradSqReal (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (Set.Icc 0 r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      continuous_fst.continuousOn.mul (hgs_c.comp hmap.continuousOn hmaps)
    have hint_prod : Integrable (fun p : ℝ × ℝ =>
        p.1 * gradSqReal (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        ((volume.restrict (Set.Ioc 0 r)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact (hF_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hm1 := hint_prod.integral_prod_left.aestronglyMeasurable
    refine hm1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    unfold circleEnergyDensity
    rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
    congr 1
    have hz := hz_ball ρ ⟨hρ.1.le, hρ.2⟩ θ
    unfold phaseGradSq
    split_ifs with hpos
    · rfl
    · set z : ℂ := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hv0 : regPhase ε w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
      have hmin : IsLocalMin (regPhase ε w) z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
        rw [hv0]; exact (hbounds u hu).1
      symm; simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
  have hced_reg_bound : ∀ ε, 0 < ε → ∀ ρ ∈ Set.Ioc (0 : ℝ) r,
      ‖circleEnergyDensity (regPhase ε w) z₀ ρ‖ ≤ 2 * Real.pi * r * L ^ 2 := by
    intro ε hε ρ hρ
    obtain ⟨_, _, hgrad, _⟩ := hw.reg_properties hε
    unfold circleEnergyDensity
    have hnn_int : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      intervalIntegral.integral_nonneg h2pi_nn (fun θ _ => phaseGradSq_nonneg _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ.1.le hnn_int)]
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ L ^ 2 := by
      intro θ _
      have hz := hz_ball ρ ⟨hρ.1.le, hρ.2⟩ θ
      have hz_c := hz_cb ρ ⟨hρ.1.le, hρ.2⟩ θ
      have hle_gs : phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
          gradSqReal (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        unfold phaseGradSq; split_ifs
        · exact le_rfl
        · exact gradSqReal_nonneg _ _
      rw [hgrad _ hz] at hle_gs
      have hψ' := smoothPosApproxDeriv_bounds hε (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hpg_le : phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ L ^ 2 := by
        unfold phaseGradSq; split_ifs with hpos
        · exact hL _ hz_c hpos
        · exact sq_nonneg L
      have hsq1 : smoothPosApproxDeriv ε (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 ≤ 1 := by
        nlinarith [hψ'.1, hψ'.2]
      exact hle_gs.trans ((mul_le_of_le_one_left (phaseGradSq_nonneg _ _) hsq1).trans hpg_le)
    have hint_θ : IntervalIntegrable (fun θ =>
        phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) := by
      -- Bounded measurable on `[0, 2π]`:
      obtain ⟨hcd, hbounds, _, _⟩ := hw.reg_properties hε
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
        (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
      have hc : ContinuousOn (fun θ : ℝ => phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Set.Icc 0 (2 * Real.pi)) := by
        refine (hgs_c.comp (by fun_prop) (fun θ _ => hz_ball ρ ⟨hρ.1.le, hρ.2⟩ θ)).congr (fun θ _ => ?_)
        have hz := hz_ball ρ ⟨hρ.1.le, hρ.2⟩ θ
        unfold phaseGradSq; split_ifs with hpos
        · rfl
        · set z : ℂ := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hv0 : regPhase ε w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
          have hmin : IsLocalMin (regPhase ε w) z := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            rw [hv0]; exact (hbounds u hu).1
          change (0 : ℝ) = gradSqReal (regPhase ε w) z
          simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      exact hc.intervalIntegrable_of_Icc h2pi_nn
    have hmono := intervalIntegral.integral_mono_on h2pi_nn hint_θ (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hmul := mul_le_mul hρ.2 hmono hnn_int hr0.le
    linarith
  have hde : Tendsto (fun ε => dirichletEnergy (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ))
      (𝓝 (dirichletEnergy w z₀ r)) := by
    unfold dirichletEnergy
    refine intervalIntegral_tendsto_of_dominated hr0.le (by positivity)
      (Filter.eventually_of_mem self_mem_nhdsWithin hced_reg_meas)
      (Filter.eventually_of_mem self_mem_nhdsWithin hced_reg_bound) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    exact hced_ρ ρ ⟨hρ.1.le, hρ.2⟩
  have hint_ced : IntervalIntegrable (circleEnergyDensity w z₀) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le]
    have hseq : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
    have hlim_seq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall hseq⟩
    have hm : AEStronglyMeasurable (circleEnergyDensity w z₀) (volume.restrict (Set.Ioc 0 r)) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => hced_reg_meas _ (hseq n))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
            exact (hced_ρ ρ ⟨hρ.1.le, hρ.2⟩).comp hlim_seq)
    refine Integrable.mono' (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => 2 * Real.pi * r * L ^ 2) (Set.Ioc 0 r) volume) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    have hlim_norm := ((hced_ρ ρ ⟨hρ.1.le, hρ.2⟩).comp hlim_seq).norm
    exact le_of_tendsto hlim_norm (Filter.Eventually.of_forall fun n => hced_reg_bound _ (hseq n) ρ hρ)
  exact ⟨hcm, hcmsq, hced_ρ r ⟨hr0.le, le_rfl⟩, hde, hint_ced⟩

lemma IsSubharmonicPhase.dirichletEnergy_nonneg {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (_hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 ≤ r) :
    0 ≤ dirichletEnergy w z₀ r := by
  unfold dirichletEnergy circleEnergyDensity
  refine intervalIntegral.integral_nonneg hr0 (fun ρ hρ => ?_)
  exact mul_nonneg hρ.1 (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => phaseGradSq_nonneg _ _))

lemma IsSubharmonicPhase.dirichletEnergy_mono {w : ℂ → ℝ} {z₀ : ℂ} {R r₁ r₂ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ < R) :
    dirichletEnergy w z₀ r₁ ≤ dirichletEnergy w z₀ r₂ := by
  have hint2 := (hw.reg_tendsto_all (lt_of_lt_of_le hr₁ hr₁₂) hr₂R).2.2.2.2
  have hint1 : IntervalIntegrable (circleEnergyDensity w z₀) volume 0 r₁ :=
    hint2.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]; exact ⟨hr₁.le, hr₁₂⟩))
  have hint12 : IntervalIntegrable (circleEnergyDensity w z₀) volume r₁ r₂ :=
    hint2.mono_set (by
      rw [Set.uIcc_of_le hr₁₂, Set.uIcc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]
      exact fun x hx => ⟨hr₁.le.trans hx.1, hx.2⟩)
  unfold dirichletEnergy
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint12]
  have hnn : 0 ≤ ∫ ρ in r₁..r₂, circleEnergyDensity w z₀ ρ := by
    refine intervalIntegral.integral_nonneg hr₁₂ (fun ρ hρ => ?_)
    unfold circleEnergyDensity
    exact mul_nonneg (hr₁.le.trans hρ.1) (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => phaseGradSq_nonneg _ _))
  linarith

/-- Circle submean inequality `w(z₀) ≤ (2π)⁻¹ ∫₀^{2π} w(z₀ + r e^{iθ}) dθ` for any
    `IsSubharmonicPhase`. -/
theorem IsSubharmonicPhase.circleMean_ge {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) :
    w z₀ ≤ circleMean w z₀ r := by
  have hlim_lhs : Tendsto (fun ε => regPhase ε w z₀) (𝓝[>] (0 : ℝ)) (𝓝 (w z₀)) := by
    have hnn := hw.nonneg z₀ (Metric.mem_ball_self (lt_trans hr0 hrR))
    simpa [regPhase, max_eq_left hnn] using smoothPosApprox_tendsto (w z₀)
  have hlim_rhs := (hw.reg_tendsto_all hr0 hrR).1
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
  exact (c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap).1 r hr0 hrR

/-- Circle submean-square inequality `w(z₀)² ≤ (2π)⁻¹ m_w(z₀, r)` for any `IsSubharmonicPhase`. -/
theorem IsSubharmonicPhase.circleMeanSq_ge {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) :
    w z₀ ^ 2 ≤ (2 * Real.pi)⁻¹ * circleMeanSq w z₀ r := by
  have hcm := hw.circleMean_ge hr0 hrR
  have hnn0 := hw.nonneg z₀ (Metric.mem_ball_self (lt_trans hr0 hrR))
  -- By Cauchy–Schwarz on `[0, 2π]`: `(∫ w dθ)² ≤ 2π ∫ w² dθ`!
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hc_w : ContinuousOn (fun θ : ℝ => w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Set.Icc 0 (2 * Real.pi)) :=
    hw.continuousOn.comp (by fun_prop) (fun θ _ => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR)
  set c : ℝ := circleMean w z₀ r
  have hnn_sq : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - c) ^ 2 :=
    intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => sq_nonneg _)
  have hi2 : IntervalIntegrable (fun θ => w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
      volume 0 (2 * Real.pi) := (hc_w.pow 2).intervalIntegrable_of_Icc h2pi_pos.le
  have hi1 : IntervalIntegrable (fun θ => 2 * c * w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      volume 0 (2 * Real.pi) := (hc_w.const_mul _).intervalIntegrable_of_Icc h2pi_pos.le
  have hexp : ∀ θ, (w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - c) ^ 2 =
      w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 -
      2 * c * w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) + c ^ 2 := fun _ => by ring
  simp_rw [hexp] at hnn_sq
  rw [intervalIntegral.integral_add (hi2.sub hi1) (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnn_sq
  have hc_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      2 * Real.pi * c := by
    dsimp [c, circleMean]
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul]
  rw [hc_int] at hnn_sq
  have hcs : c ^ 2 ≤ (2 * Real.pi)⁻¹ * circleMeanSq w z₀ r := by
    unfold circleMeanSq
    rw [← div_eq_inv_mul, le_div_iff₀ h2pi_pos]
    nlinarith
  exact (pow_le_pow_left₀ hnn0 hcm 2).trans hcs

/-- Maximum principle on `B(z₀, r)` for an `IsSubharmonicPhase`: if `w` is positive somewhere in
    `B(z₀, r)` (`0 < r < R`), then `w` is positive somewhere on `∂B(z₀, r)`. -/
theorem IsSubharmonicPhase.max_principle_pos {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R)
    (hpos : ∃ y ∈ Metric.ball z₀ r, 0 < w y) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  -- Maximize `w` on compact `closedBall z₀ r`, then maximize `‖z - z₀‖` on the compact maximizer set!
  have hcb_comp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
  have hcb_sub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
  have hcb_ne : (Metric.closedBall z₀ r).Nonempty := ⟨z₀, Metric.mem_closedBall_self hr0.le⟩
  obtain ⟨zM, hzM_mem, hzM_max⟩ := hcb_comp.exists_isMaxOn hcb_ne (hw.continuousOn.mono hcb_sub)
  set M : ℝ := w zM
  rcases hpos with ⟨y, hy_ball, hy_pos⟩
  have hM_pos : 0 < M := lt_of_lt_of_le hy_pos (hzM_max (Metric.ball_subset_closedBall hy_ball))
  -- Compact nonempty maximizer set `K = {z ∈ closedBall z₀ r | w z = M}`:
  let K : Set ℂ := {z ∈ Metric.closedBall z₀ r | w z = M}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed (Metric.closedBall z₀ r ∩ w ⁻¹' {M}) :=
      (hw.continuousOn.mono hcb_sub).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
    convert h1 using 1; ext z; simp [K]
  have hK_comp : IsCompact K := hcb_comp.of_isClosed_subset hK_closed (fun _ hz => hz.1)
  have hK_ne : K.Nonempty := ⟨zM, hzM_mem, rfl⟩
  obtain ⟨zstar, hzstar_K, hzstar_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne (continuous_id.dist (continuous_const (y := z₀))).continuousOn
  -- Show `dist zstar z₀ = r`: if `dist zstar z₀ < r`, pick a tiny circle around `zstar` inside `B(z₀, r)`
  -- whose outermost point has `dist > dist zstar z₀`, hence `w < M`, contradicting `circleMean_ge`!
  have hdist_eq : dist zstar z₀ = r := by
    have hle : dist zstar z₀ ≤ r := Metric.mem_closedBall.mp hzstar_K.1
    by_contra hne
    have hlt : dist zstar z₀ < r := lt_of_le_of_ne hle hne
    set δ : ℝ := (r - dist zstar z₀) / 2
    have hδ0 : 0 < δ := by dsimp [δ]; linarith
    have hsub : Metric.ball zstar (2 * δ) ⊆ Metric.ball z₀ R := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      have h1 : dist z z₀ < r := (dist_triangle z zstar z₀).trans_lt (by dsimp [δ] at hz; linarith)
      exact h1.trans hrR
    have hw_shift : IsSubharmonicPhase w zstar (2 * δ) := hw.shift_ball hsub
    -- Outermost point on `∂B(zstar, δ)` has `dist > dist zstar z₀`, so `w < M` there!
    set θ0 : ℝ := if zstar = z₀ then 0 else Complex.arg (zstar - z₀)
    have hz_out_dist : dist zstar z₀ < dist (zstar + (δ : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I)) z₀ := by
      by_cases hzz : zstar = z₀
      · subst hzz
        simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hδ0.le,
          Complex.norm_exp_ofReal_mul_I, hδ0]
      · have hne0 : zstar - z₀ ≠ 0 := sub_ne_zero.mpr hzz
        have hθ0 : θ0 = Complex.arg (zstar - z₀) := if_neg hzz
        rw [hθ0, dist_eq_norm, dist_eq_norm]
        have hpolar : zstar - z₀ = (‖zstar - z₀‖ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I (zstar - z₀)).symm
        have hadd : zstar + (δ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) - z₀ =
            ((‖zstar - z₀‖ + δ : ℝ) : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) := by
          calc zstar + (δ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) - z₀
              = (zstar - z₀) + (δ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) := by ring
            _ = (‖zstar - z₀‖ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) +
                  (δ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) := by rw [← hpolar]
            _ = _ := by push_cast; ring
        rw [hadd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith
    have hz_out_cb : zstar + (δ : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I) ∈ Metric.closedBall z₀ r := by
      rw [Metric.mem_closedBall]
      have h1 : dist (zstar + (δ : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I)) zstar = δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (dist_triangle _ zstar z₀).trans (by dsimp [δ] at h1 ⊢; linarith)
    have hw_out_lt : w (zstar + (δ : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I)) < M := by
      have hleM := hzM_max hz_out_cb
      refine lt_of_le_of_ne hleM (fun heq => ?_)
      have hmemK : zstar + (δ : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I) ∈ K := ⟨hz_out_cb, heq⟩
      have hmax := hzstar_max hmemK
      exact not_lt_of_ge hmax hz_out_dist
    -- Shift angle `θ1 ∈ [0, 2π)` representing `θ0` mod `2π`!
    set θ1 : ℝ := if 0 ≤ θ0 then θ0 else θ0 + 2 * Real.pi
    have hθ0_bounds : -Real.pi ≤ θ0 ∧ θ0 ≤ Real.pi := by
      dsimp [θ0]; split_ifs
      · exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      · exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hθ1_mem : θ1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      dsimp [θ1]; split_ifs with h0
      · exact ⟨h0, by linarith [hθ0_bounds.2, Real.pi_pos]⟩
      · exact ⟨by linarith [hθ0_bounds.1, Real.pi_pos], by linarith [not_le.mp h0]⟩
    have hexp_eq : Complex.exp ((θ1 : ℂ) * Complex.I) = Complex.exp ((θ0 : ℂ) * Complex.I) := by
      dsimp [θ1]
      split_ifs
      · rfl
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
    -- Since `g(θ) := M - w(zstar + δ e^{iθ}) ≥ 0` is continuous on `[0, 2π]` and `> 0` at `θ1`,
    -- its integral is strictly positive, contradicting `M = w zstar ≤ circleMean w zstar δ`!
    let g : ℝ → ℝ := fun θ => M - w (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    have hg_cont : ContinuousOn g (Set.Icc 0 (2 * Real.pi)) := by
      refine continuousOn_const.sub (hw.continuousOn.comp (by fun_prop) (fun θ _ => ?_))
      have h1 : dist (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) zstar = δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hsub (by rw [Metric.mem_ball, h1]; linarith)
    have hg_nn : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ g θ := by
      intro θ _
      have hcb : zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall z₀ r := by
        rw [Metric.mem_closedBall]
        have h1 : dist (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) zstar = δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (dist_triangle _ zstar z₀).trans (by dsimp [δ] at h1 ⊢; linarith)
      exact sub_nonneg.mpr (hzM_max hcb)
    have hg_pos : 0 < g θ1 := by
      dsimp [g]; rw [hexp_eq]; linarith
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hg_int_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      obtain ⟨η, hη0, hη⟩ := Metric.continuousWithinAt_iff.mp (hg_cont θ1 hθ1_mem) (g θ1 / 2) (half_pos hg_pos)
      set a : ℝ := max 0 (θ1 - η / 2)
      set b : ℝ := min (2 * Real.pi) (θ1 + η / 2)
      have hab : a < b := by
        dsimp [a, b]
        rcases eq_or_lt_of_le hθ1_mem.1 with h0 | h0
        · rw [← h0]; simp only [zero_sub, zero_add]
          rw [max_eq_left (by linarith), lt_min_iff]
          exact ⟨h2pi_pos, half_pos hη0⟩
        · rcases eq_or_lt_of_le hθ1_mem.2 with h2p | h2p
          · rw [h2p]; rw [min_eq_left (by linarith), max_lt_iff]
            exact ⟨h2pi_pos, by linarith⟩
          · exact max_lt (lt_min h2pi_pos (by linarith)) (lt_min (by linarith) (by linarith))
      have ha0 : 0 ≤ a := le_max_left _ _
      have hb2pi : b ≤ 2 * Real.pi := min_le_left _ _
      have hsub_ab : Set.Icc a b ⊆ Set.Icc 0 (2 * Real.pi) := fun x hx => ⟨ha0.trans hx.1, hx.2.trans hb2pi⟩
      have hge_half : ∀ θ ∈ Set.Icc a b, g θ1 / 2 ≤ g θ := by
        intro θ hθ
        have hdist : dist θ θ1 < η := by
          rw [Real.dist_eq, abs_lt]
          have h1 : θ1 - η / 2 ≤ a := le_max_right _ _
          have h2 : b ≤ θ1 + η / 2 := min_le_right _ _
          exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have h3 := hη (hsub_ab hθ) hdist
        rw [Real.dist_eq] at h3
        linarith [(abs_lt.mp h3).1]
      have hi_0a : IntervalIntegrable g volume 0 a := (hg_cont.mono (fun x hx => ⟨hx.1, hx.2.trans (hab.le.trans hb2pi)⟩)).intervalIntegrable_of_Icc ha0
      have hi_ab : IntervalIntegrable g volume a b := (hg_cont.mono hsub_ab).intervalIntegrable_of_Icc hab.le
      have hi_b2 : IntervalIntegrable g volume b (2 * Real.pi) := (hg_cont.mono (fun x hx => ⟨(ha0.trans hab.le).trans hx.1, hx.2⟩)).intervalIntegrable_of_Icc hb2pi
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hi_0a hi_ab
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hi_0a.trans hi_ab) hi_b2
      have hnn1 : 0 ≤ ∫ θ in (0 : ℝ)..a, g θ :=
        intervalIntegral.integral_nonneg ha0 (fun x hx => hg_nn x ⟨hx.1, hx.2.trans (hab.le.trans hb2pi)⟩)
      have hnn2 : 0 ≤ ∫ θ in b..(2 * Real.pi), g θ :=
        intervalIntegral.integral_nonneg hb2pi (fun x hx => hg_nn x ⟨(ha0.trans hab.le).trans hx.1, hx.2⟩)
      have hpos_ab : (b - a) * (g θ1 / 2) ≤ ∫ θ in a..b, g θ := by
        have hm := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (μ := volume)) hi_ab hge_half
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        exact hm
      have hpos_prod : 0 < (b - a) * (g θ1 / 2) := mul_pos (sub_pos.mpr hab) (half_pos hg_pos)
      linarith
    have hcm_ge := hw_shift.circleMean_ge hδ0 (by linarith : δ < 2 * δ)
    rw [hzstar_K.2] at hcm_ge
    have hw_int : IntervalIntegrable (fun θ => w (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        volume 0 (2 * Real.pi) :=
      (hw.continuousOn.comp (by fun_prop) (fun θ _ => by
        have h1 : dist (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) zstar = δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hsub (by rw [Metric.mem_ball, h1]; linarith))).intervalIntegrable_of_Icc h2pi_pos.le
    have hg_eval : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
        2 * Real.pi * M - ∫ θ in (0 : ℝ)..(2 * Real.pi),
          w (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      dsimp [g]
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume)) hw_int,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    unfold circleMean at hcm_ge
    rw [← div_eq_inv_mul, le_div_iff₀ h2pi_pos] at hcm_ge
    linarith
  -- Write `zstar = z₀ + r e^{i θ}` with `θ ∈ [0, 2π]`!
  set θ : ℝ := if 0 ≤ Complex.arg (zstar - z₀) then Complex.arg (zstar - z₀)
               else Complex.arg (zstar - z₀) + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp [θ]
    split_ifs with h1
    · exact ⟨h1, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg (zstar - z₀)], by linarith [not_le.mp h1]⟩
  have hzstar_eq : z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = zstar := by
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) := by
      dsimp [θ]
      split_ifs
      · rfl
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
        rw [h2pi, mul_one]
    rw [hexp, ← hdist_eq, dist_eq_norm, Complex.norm_mul_exp_arg_mul_I]
    ring
  exact ⟨θ, hθ_mem, by rw [hzstar_eq, hzstar_K.2]; exact hM_pos⟩

/-- **Lemma 4.1(a) — Integrated Flux Inequality:**
    For any `IsSubharmonicPhase w z₀ R` and `0 < r₁ ≤ r₂ < R`,
    `∫_{r₁}^{r₂} (2 / ρ) * I_w(z₀, ρ) dρ ≤ m_w(z₀, r₂) - m_w(z₀, r₁)`. -/
theorem lemma_4_1_a_integrated_flux {w : ℂ → ℝ} {z₀ : ℂ} {R r₁ r₂ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ < R) :
    (∫ ρ in r₁..r₂, (2 / ρ) * dirichletEnergy w z₀ ρ) ≤
      circleMeanSq w z₀ r₂ - circleMeanSq w z₀ r₁ := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- Prove for `regPhase ε w` first, then pass `ε ↓ 0` by DCT!
  have hreg : ∀ ε, 0 < ε →
      (∫ ρ in r₁..r₂, (2 / ρ) * dirichletEnergy (regPhase ε w) z₀ ρ) ≤
        circleMeanSq (regPhase ε w) z₀ r₂ - circleMeanSq (regPhase ε w) z₀ r₁ := by
    intro ε hε
    obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
    have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
    rw [hcore.2.2.1 r₁ r₂ hr₁ hr₁₂ hr₂R]
    -- Compare integrands pointwise on `[r₁, r₂]` using `hcore.2.1`!
    have hint_lhs : IntervalIntegrable (fun ρ => (2 / ρ) * dirichletEnergy (regPhase ε w) z₀ ρ)
        volume r₁ r₂ := by
      have hc1 : ContinuousOn (fun ρ : ℝ => 2 / ρ) (Set.Icc r₁ r₂) :=
        continuousOn_const.div continuousOn_id (fun ρ hρ => (lt_of_lt_of_le hr₁ hρ.1).ne')
      have hc2 : ContinuousOn (fun ρ => dirichletEnergy (regPhase ε w) z₀ ρ) (Set.Icc r₁ r₂) :=
        fun ρ hρ => (hcore.2.2.2 ρ (lt_of_lt_of_le hr₁ hρ.1) (lt_of_le_of_lt hρ.2 hr₂R)).continuousAt.continuousWithinAt
      exact (hc1.mul hc2).intervalIntegrable_of_Icc hr₁₂
    have hint_rhs : IntervalIntegrable (fun ρ => 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Real.cos θ * partialX (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
           Real.sin θ * partialY (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
        volume r₁ r₂ := by
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hvx_c : ContinuousOn (partialX (regPhase ε w)) (Metric.ball z₀ R) :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
      have hvy_c : ContinuousOn (partialY (regPhase ε w)) (Metric.ball z₀ R) :=
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
      have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by fun_prop
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hr₁.le.trans h1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt h2 hr₂R
      have hF_c : ContinuousOn (fun p : ℝ × ℝ =>
          2 * (regPhase ε w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) *
            (Real.cos p.2 * partialX (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
             Real.sin p.2 * partialY (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))))
          (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        continuousOn_const.mul ((hcd.continuousOn.comp hmap.continuousOn hmaps).mul
          (((Real.continuous_cos.comp continuous_snd).continuousOn.mul (hvx_c.comp hmap.continuousOn hmaps)).add
           ((Real.continuous_sin.comp continuous_snd).continuousOn.mul (hvy_c.comp hmap.continuousOn hmaps))))
      have hint_prod : Integrable (fun p : ℝ × ℝ =>
          2 * (regPhase ε w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) *
            (Real.cos p.2 * partialX (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
             Real.sin p.2 * partialY (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))))
          ((volume.restrict (Set.Ioc r₁ r₂)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact (hF_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁₂]
      refine IntegrableOn.congr_fun hint_prod.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
      rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr₁₂ hint_lhs hint_rhs (fun ρ hρ => ?_)
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₁ hρ.1
    have hρ_R : ρ < R := lt_of_le_of_lt hρ.2 hr₂R
    have hflux := hcore.2.1 ρ hρ_pos hρ_R
    have hmul : (2 / ρ) * dirichletEnergy (regPhase ε w) z₀ ρ ≤
        (2 / ρ) * (ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.cos θ * partialX (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             Real.sin θ * partialY (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
      mul_le_mul_of_nonneg_left hflux (by positivity)
    have hsimp : (2 / ρ) * (ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.cos θ * partialX (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             Real.sin θ * partialY (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.cos θ * partialX (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             Real.sin θ * partialY (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hρ_pos.ne']
    linarith
  -- Pass `ε ↓ 0` by DCT on `[r₁, r₂]`!
  obtain ⟨L, hL0, hL⟩ := hw.grad_bounded r₂ (lt_of_lt_of_le hr₁ hr₁₂) hr₂R
  set B : ℝ := (2 / r₁) * (2 * Real.pi * r₂ ^ 2 * L ^ 2)
  have hlim_lhs : Tendsto (fun ε => ∫ ρ in r₁..r₂, (2 / ρ) * dirichletEnergy (regPhase ε w) z₀ ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ρ in r₁..r₂, (2 / ρ) * dirichletEnergy w z₀ ρ)) := by
    refine intervalIntegral_tendsto_of_dominated hr₁₂ (B := B) (by positivity) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
      have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
      have hc : ContinuousOn (fun ρ => (2 / ρ) * dirichletEnergy (regPhase ε w) z₀ ρ) (Set.Ioc r₁ r₂) :=
        (continuousOn_const.div continuousOn_id (fun ρ hρ => (lt_trans hr₁ hρ.1).ne')).mul
          (fun ρ hρ => (hcore.2.2.2 ρ (lt_trans hr₁ hρ.1) (lt_of_le_of_lt hρ.2 hr₂R)).continuousAt.continuousWithinAt)
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε hε ρ hρ
      have hρ_pos : 0 < ρ := lt_trans hr₁ hρ.1
      have hde_nn : 0 ≤ dirichletEnergy (regPhase ε w) z₀ ρ := by
        unfold dirichletEnergy circleEnergyDensity
        exact intervalIntegral.integral_nonneg hρ_pos.le (fun s hs =>
          mul_nonneg hs.1 (intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => phaseGradSq_nonneg _ _)))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hde_nn)]
      have h2div : 2 / ρ ≤ 2 / r₁ := div_le_div_of_nonneg_left (by norm_num) hr₁ hρ.1.le
      -- Bound `dirichletEnergy (regPhase ε w) z₀ ρ ≤ 2π r₂² L²`:
      have hde_le : dirichletEnergy (regPhase ε w) z₀ ρ ≤ 2 * Real.pi * r₂ ^ 2 * L ^ 2 := by
        obtain ⟨hcd, hbounds, hgrad, hlap⟩ := hw.reg_properties hε
        have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
        have hde_mono : dirichletEnergy (regPhase ε w) z₀ ρ ≤ dirichletEnergy (regPhase ε w) z₀ r₂ := by
          have hint_r₂ : IntervalIntegrable (circleEnergyDensity (regPhase ε w) z₀) volume 0 r₂ := by
            have h1 := (hw.reg_tendsto_all (lt_of_lt_of_le hr₁ hr₁₂) hr₂R).2.2.2.2
            -- Directly: `circleEnergyDensity (regPhase ε w) z₀` is integrable on `[0, r₂]` via `reg_properties`!
            have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
              ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
            have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
              (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
              (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
            have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
                (Set.Icc 0 r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
              rintro ⟨s, θ⟩ ⟨⟨hs1, hs2⟩, _⟩
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs1, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact lt_of_le_of_lt hs2 hr₂R
            have hint_p : Integrable (fun p : ℝ × ℝ =>
                p.1 * gradSqReal (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
                ((volume.restrict (Set.Ioc 0 r₂)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
              rw [Measure.prod_restrict]
              exact ((continuous_fst.continuousOn.mul (hgs_c.comp (by fun_prop) hmaps)).integrableOn_compact
                (isCompact_Icc.prod isCompact_Icc)).mono_set
                (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]
            refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun s hs => ?_) measurableSet_Ioc
            unfold circleEnergyDensity
            rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
            congr 1
            have hz : z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact lt_of_le_of_lt hs.2 hr₂R
            unfold phaseGradSq; split_ifs with hpos
            · rfl
            · have hv0 : regPhase ε w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
                le_antisymm (not_lt.mp hpos) (hbounds _ hz).1
              have hmin : IsLocalMin (regPhase ε w) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
                rw [hv0]; exact (hbounds u hu).1
              symm; simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
          have h1 := hint_r₂.mono_set (by
            rw [Set.uIcc_of_le hρ_pos.le, Set.uIcc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]
            exact fun x hx => ⟨hx.1, hx.2.trans hρ.2⟩)
          have h2 := hint_r₂.mono_set (by
            rw [Set.uIcc_of_le hρ.2, Set.uIcc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]
            exact fun x hx => ⟨hρ_pos.le.trans hx.1, hx.2⟩)
          unfold dirichletEnergy
          rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
          have hnn : 0 ≤ ∫ s in ρ..r₂, circleEnergyDensity (regPhase ε w) z₀ s :=
            intervalIntegral.integral_nonneg hρ.2 (fun s hs =>
              mul_nonneg (hρ_pos.le.trans hs.1) (intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => phaseGradSq_nonneg _ _)))
          linarith
        -- Bound `dirichletEnergy (regPhase ε w) z₀ r₂ ≤ 2π r₂² L²`:
        refine hde_mono.trans ?_
        have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
          ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
        have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
          (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
          (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
        have hint_r₂ : IntervalIntegrable (circleEnergyDensity (regPhase ε w) z₀) volume 0 r₂ := by
          have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
              (Set.Icc 0 r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
            rintro ⟨s, θ⟩ ⟨⟨hs1, hs2⟩, _⟩
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hs1, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact lt_of_le_of_lt hs2 hr₂R
          have hint_p : Integrable (fun p : ℝ × ℝ =>
              p.1 * gradSqReal (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
              ((volume.restrict (Set.Ioc 0 r₂)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
            rw [Measure.prod_restrict]
            exact ((continuous_fst.continuousOn.mul (hgs_c.comp (by fun_prop) hmaps)).integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]
          refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun s hs => ?_) measurableSet_Ioc
          unfold circleEnergyDensity
          rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
          congr 1
          have hz : z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact lt_of_le_of_lt hs.2 hr₂R
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase ε w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
              le_antisymm (not_lt.mp hpos) (hbounds _ hz).1
            have hmin : IsLocalMin (regPhase ε w) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds u hu).1
            symm; simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
        have hpt_s : ∀ s ∈ Set.Icc (0 : ℝ) r₂, circleEnergyDensity (regPhase ε w) z₀ s ≤ 2 * Real.pi * r₂ * L ^ 2 := by
          intro s hs
          unfold circleEnergyDensity
          have hmaps_s : MapsTo (fun θ : ℝ => z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hs.1, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact lt_of_le_of_lt hs.2 hr₂R
          have hc_s : ContinuousOn (fun θ : ℝ => phaseGradSq (regPhase ε w) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
              (Set.Icc 0 (2 * Real.pi)) := by
            refine (hgs_c.comp (by fun_prop) hmaps_s).congr (fun θ hθ => ?_)
            have hz := hmaps_s hθ
            set z : ℂ := z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
            unfold phaseGradSq; split_ifs with hpos
            · rfl
            · have hv0 : regPhase ε w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
              have hmin : IsLocalMin (regPhase ε w) z := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
                rw [hv0]; exact (hbounds u hu).1
              dsimp only [Function.comp_def]
              change (0 : ℝ) = gradSqReal (regPhase ε w) z
              rw [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]; simp
          have hpt_θ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              phaseGradSq (regPhase ε w) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ L ^ 2 := by
            intro θ hθ
            have hz := hmaps_s hθ
            set z : ℂ := z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
            have hz_c : z ∈ Metric.closedBall z₀ r₂ := by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hs.2
            have hle1 : phaseGradSq (regPhase ε w) z ≤ gradSqReal (regPhase ε w) z := by
              unfold phaseGradSq; split_ifs; exact le_rfl; exact gradSqReal_nonneg _ _
            rw [hgrad z hz] at hle1
            have hψ' := smoothPosApproxDeriv_bounds hε (w z)
            have hsq1 : smoothPosApproxDeriv ε (w z) ^ 2 ≤ 1 := by nlinarith [hψ'.1, hψ'.2]
            have hpg : phaseGradSq w z ≤ L ^ 2 := by
              unfold phaseGradSq; split_ifs with hpos; exact hL z hz_c hpos; exact sq_nonneg L
            exact hle1.trans ((mul_le_of_le_one_left (phaseGradSq_nonneg _ _) hsq1).trans hpg)
          have hm := intervalIntegral.integral_mono_on h2pi_nn (hc_s.intervalIntegrable_of_Icc h2pi_nn)
            (intervalIntegrable_const (μ := volume)) hpt_θ
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
          have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
              phaseGradSq (regPhase ε w) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
            intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => phaseGradSq_nonneg _ _)
          have hmul := mul_le_mul hs.2 hm hnn (lt_of_lt_of_le hr₁ hr₁₂).le
          linarith
        have hmono := intervalIntegral.integral_mono_on (lt_of_lt_of_le hr₁ hr₁₂).le hint_r₂
          (intervalIntegrable_const (μ := volume)) hpt_s
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        unfold dirichletEnergy
        nlinarith
      exact mul_le_mul h2div hde_le hde_nn (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      exact tendsto_const_nhds.mul
        (hw.reg_tendsto_all (lt_trans hr₁ hρ.1) (lt_of_le_of_lt hρ.2 hr₂R)).2.2.2.1
  have hlim_rhs : Tendsto (fun ε => circleMeanSq (regPhase ε w) z₀ r₂ - circleMeanSq (regPhase ε w) z₀ r₁)
      (𝓝[>] (0 : ℝ)) (𝓝 (circleMeanSq w z₀ r₂ - circleMeanSq w z₀ r₁)) :=
    (hw.reg_tendsto_all (lt_of_lt_of_le hr₁ hr₁₂) hr₂R).2.1.sub
      (hw.reg_tendsto_all hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)).2.1
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.eventually_of_mem self_mem_nhdsWithin hreg)

lemma IsSubharmonicPhase.circleMeanSq_mono {w : ℂ → ℝ} {z₀ : ℂ} {R r₁ r₂ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ < R) :
    circleMeanSq w z₀ r₁ ≤ circleMeanSq w z₀ r₂ := by
  have hflux := lemma_4_1_a_integrated_flux hw hr₁ hr₁₂ hr₂R
  have hnn : 0 ≤ ∫ ρ in r₁..r₂, (2 / ρ) * dirichletEnergy w z₀ ρ :=
    intervalIntegral.integral_nonneg hr₁₂ (fun ρ hρ => by
      have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁ hρ.1
      exact mul_nonneg (by positivity) (hw.dirichletEnergy_nonneg hρ0.le))
  linarith

/-- **Lemma 4.1(a) — Smooth Cutoff Upper Bound:**
    For any `IsSubharmonicPhase w z₀ R` and `0 < r` with `2 * r < R`,
    `I_w(z₀, r) ≤ (48 π / 7) * avg_{B(z₀, 2r)} w²`. -/
theorem lemma_4_1_a_cutoff_upper {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (h2rR : 2 * r < R) :
    dirichletEnergy w z₀ r ≤ (48 * Real.pi / 7) * discAvgSq w z₀ (2 * r) := by
  -- For every `s ∈ [3r/2, 2r]`, `(2/3) I_w(r) ≤ ∫_r^{3r/2} (2/ρ) I_w(ρ) dρ ≤ m_w(s)`!
  have hstep1 : ∀ s ∈ Set.Icc (3 * r / 2) (2 * r),
      (2 / 3 : ℝ) * dirichletEnergy w z₀ r ≤ circleMeanSq w z₀ s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hsR : s < R := lt_of_le_of_lt hs.2 h2rR
    have hflux := lemma_4_1_a_integrated_flux hw hr0 (by linarith [hs.1] : r ≤ s) hsR
    have hm_nn : 0 ≤ circleMeanSq w z₀ r :=
      intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
    -- Split `[r, s]` at `3r/2`:
    have hint_rs : IntervalIntegrable (fun ρ => (2 / ρ) * dirichletEnergy w z₀ ρ) volume r s := by
      have hint_s := (hw.reg_tendsto_all hs0 hsR).2.2.2.2
      have hcont_I : ContinuousOn (fun ρ => dirichletEnergy w z₀ ρ) (Set.Icc 0 s) := by
        simpa [dirichletEnergy, Set.uIcc_of_le hs0.le] using
          intervalIntegral.continuousOn_primitive_interval' hint_s left_mem_uIcc
      have hmeas_I : AEStronglyMeasurable (fun ρ => dirichletEnergy w z₀ ρ) (volume.restrict (Set.Ioc r s)) :=
        (hcont_I.mono (fun ρ hρ => ⟨hr0.le.trans hρ.1.le, hρ.2⟩)).aestronglyMeasurable measurableSet_Ioc
      have hmeas_div : AEStronglyMeasurable (fun ρ : ℝ => 2 / ρ) (volume.restrict (Set.Ioc r s)) :=
        (continuousOn_const.div continuousOn_id (fun ρ hρ => (lt_trans hr0 hρ.1).ne')).aestronglyMeasurable measurableSet_Ioc
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hs.1])]
      refine Integrable.mono'
        (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (2 / r) * dirichletEnergy w z₀ s) (Set.Ioc r s) volume)
        (hmeas_div.mul hmeas_I) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      have hρ0 : 0 < ρ := lt_trans hr0 hρ.1
      have hnn := hw.dirichletEnergy_nonneg hρ0.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hr0 hρ.1.le)
        (hw.dirichletEnergy_mono hρ0 hρ.2 hsR) hnn (by positivity)
    have h1 : IntervalIntegrable (fun ρ => (2 / ρ) * dirichletEnergy w z₀ ρ) volume r (3 * r / 2) :=
      hint_rs.mono_set (by
        rw [Set.uIcc_of_le (by linarith : r ≤ 3 * r / 2), Set.uIcc_of_le (by linarith [hs.1])]
        exact fun x hx => ⟨hx.1, hx.2.trans hs.1⟩)
    have h2 : IntervalIntegrable (fun ρ => (2 / ρ) * dirichletEnergy w z₀ ρ) volume (3 * r / 2) s :=
      hint_rs.mono_set (by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le (by linarith [hs.1])]
        exact fun x hx => ⟨(by linarith : r ≤ 3 * r / 2).trans hx.1, hx.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2] at hflux
    have hnn2 : 0 ≤ ∫ ρ in (3 * r / 2)..s, (2 / ρ) * dirichletEnergy w z₀ ρ :=
      intervalIntegral.integral_nonneg hs.1 (fun ρ hρ => by
        have hρ0 : 0 < ρ := by linarith [hρ.1]
        exact mul_nonneg (by positivity) (hw.dirichletEnergy_nonneg hρ0.le))
    have hpt : ∀ ρ ∈ Set.Icc r (3 * r / 2),
        (4 / (3 * r)) * dirichletEnergy w z₀ r ≤ (2 / ρ) * dirichletEnergy w z₀ ρ := by
      intro ρ hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le hr0 hρ.1
      have hdiv : 4 / (3 * r) ≤ 2 / ρ := by
        rw [div_le_div_iff₀ (by positivity) hρ0]
        linarith [hρ.2]
      exact mul_le_mul hdiv
        (hw.dirichletEnergy_mono hr0 hρ.1 (by linarith [hρ.2]))
        (hw.dirichletEnergy_nonneg hr0.le) (by positivity)
    have hmono := intervalIntegral.integral_mono_on (by linarith : r ≤ 3 * r / 2)
      (intervalIntegrable_const (μ := volume)) h1 hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hcalc : (3 * r / 2 - r) * (4 / (3 * r) * dirichletEnergy w z₀ r) =
        (2 / 3 : ℝ) * dirichletEnergy w z₀ r := by
      field_simp [hr0.ne']; ring
    linarith
  -- Multiply by `s` and integrate over `[3r/2, 2r]`!
  have hcm_cont : ContinuousOn (fun s => circleMeanSq w z₀ s) (Set.Icc 0 (2 * r)) := by
    have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 (2 * r) ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt h2 h2rR
    have hF_c : ContinuousOn (fun p : ℝ × ℝ => w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
        (Set.Icc 0 (2 * r) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      (hw.continuousOn.comp hmap.continuousOn hmaps).pow 2
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_c
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δu, hδu, hbound⟩ := huc (η / (4 * Real.pi)) (by positivity)
    refine ⟨δu, hδu, fun s' hs' hdist => ?_⟩
    rw [Real.dist_eq]
    have hi1 : IntervalIntegrable (fun θ => w (z₀ + (s' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        volume 0 (2 * Real.pi) :=
      (hF_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hs', hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
    have hi2 : IntervalIntegrable (fun θ => w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        volume 0 (2 * Real.pi) :=
      (hF_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hs, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
    unfold circleMeanSq
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_nn (f := fun θ =>
      w (z₀ + (s' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 -
      w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |w (z₀ + (s' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 -
         w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2| ≤ η / (4 * Real.pi) := fun θ hθ =>
      (hbound (s', θ) ⟨hs', hθ⟩ (s, θ) ⟨hs, hθ⟩ (by simpa [Prod.dist_eq] using hdist)).le
    have hmono := intervalIntegral.integral_mono_on h2pi_nn (hi1.sub hi2).abs (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hmul : 2 * Real.pi * (η / (4 * Real.pi)) = η / 2 := by field_simp [Real.pi_pos.ne']; ring
    linarith
  have hi_0_32 : IntervalIntegrable (fun s => s * circleMeanSq w z₀ s) volume 0 (3 * r / 2) :=
    ((continuousOn_id.mul hcm_cont).mono (fun s hs => ⟨hs.1, hs.2.trans (by linarith)⟩)).intervalIntegrable_of_Icc (by linarith)
  have hi_32_2 : IntervalIntegrable (fun s => s * circleMeanSq w z₀ s) volume (3 * r / 2) (2 * r) :=
    ((continuousOn_id.mul hcm_cont).mono (fun s hs => ⟨(by linarith : (0 : ℝ) ≤ 3 * r / 2).trans hs.1, hs.2⟩)).intervalIntegrable_of_Icc (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0_32 hi_32_2
  have hnn_0_32 : 0 ≤ ∫ s in (0 : ℝ)..(3 * r / 2), s * circleMeanSq w z₀ s :=
    intervalIntegral.integral_nonneg (by linarith) (fun s hs =>
      mul_nonneg hs.1 (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)))
  have hmono_int := intervalIntegral.integral_mono_on (by linarith : 3 * r / 2 ≤ 2 * r)
    ((by fun_prop : Continuous (fun s : ℝ => s * ((2 / 3 : ℝ) * dirichletEnergy w z₀ r))).intervalIntegrable (3 * r / 2) (2 * r)) hi_32_2
    (fun s hs => mul_le_mul_of_nonneg_left (hstep1 s hs) (by linarith [hs.1]))
  rw [intervalIntegral.integral_mul_const] at hmono_int
  have hint_s : (∫ s in (3 * r / 2)..(2 * r), s) = 7 / 8 * r ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
      (fun s _ => by have h := (hasDerivAt_pow 2 s).div_const 2; convert h using 1; ring)
      (continuous_id.intervalIntegrable (3 * r / 2) (2 * r))
    rw [hftc]; ring
  rw [hint_s] at hmono_int
  have htotal : (7 / 12 : ℝ) * r ^ 2 * dirichletEnergy w z₀ r ≤
      ∫ s in (0 : ℝ)..(2 * r), s * circleMeanSq w z₀ s := by
    linarith
  unfold discAvgSq
  have hdenom : 0 < Real.pi * (2 * r) ^ 2 := by positivity
  have hgoal : (7 / 12 : ℝ) * r ^ 2 * dirichletEnergy w z₀ r ≤
      (Real.pi * (2 * r) ^ 2) * ((Real.pi * (2 * r) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(2 * r), s * circleMeanSq w z₀ s) := by
    rw [mul_inv_cancel_left₀ hdenom.ne']; exact htotal
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hrew : (48 * Real.pi / 7) * ((Real.pi * (2 * r) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(2 * r), s * circleMeanSq w z₀ s) =
      ((7 / 12 : ℝ) * r ^ 2)⁻¹ * ((Real.pi * (2 * r) ^ 2) *
        ((Real.pi * (2 * r) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(2 * r), s * circleMeanSq w z₀ s)) := by
    field_simp [hr0.ne', Real.pi_pos.ne']
    ring
  rw [hrew, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

/-- **Lemma 4.1(a) — Positive-Support Lower Bound:**
    If `w₁, w₂` are disjoint `IsSubharmonicPhase`s on `B(z₀, R)`, `0 < r < R`, `w₁(y₁) ≥ a > 0`
    for some `y₁ ∈ B(z₀, r/4)`, and `w₂(y₂) > 0` for some `y₂ ∈ B(z₀, r/4)`, then
    `I_{w₁}(z₀, r) ≥ (1 / (8 π)) * a²`. -/
theorem lemma_4_1_a_pos_support_lower {w₁ w₂ : ℂ → ℝ} {z₀ y₁ y₂ : ℂ} {R r a : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hdisj : ∀ z ∈ Metric.ball z₀ R, w₁ z * w₂ z = 0)
    (hr0 : 0 < r) (hrR : r < R)
    (hy₁ : y₁ ∈ Metric.ball z₀ (r / 4)) (ha : 0 < a) (hwa : a ≤ w₁ y₁)
    (hy₂ : y₂ ∈ Metric.ball z₀ (r / 4)) (hw₂_pos : 0 < w₂ y₂) :
    (1 / (8 * Real.pi)) * a ^ 2 ≤ dirichletEnergy w₁ z₀ r := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Step 1: Submean-square on `B(y₁, r/4) ⊆ B(z₀, r/2)` gives `m_{w₁}(z₀, r/2) ≥ (π/2) a²`!
  have hsub_ball : Metric.ball y₁ (r / 4) ⊆ Metric.ball z₀ (r / 2) := by
    intro z hz
    rw [Metric.mem_ball] at hz hy₁ ⊢
    exact (dist_triangle z y₁ z₀).trans_lt (by linarith)
  have hcb_sub_R : Metric.closedBall z₀ (r / 2) ⊆ Metric.ball z₀ R :=
    Metric.closedBall_subset_ball (by linarith)
  have hcb_y₁_sub : Metric.closedBall y₁ (r / 4) ⊆ Metric.closedBall z₀ (r / 2) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    rw [Metric.mem_ball] at hy₁
    exact (dist_triangle z y₁ z₀).trans (by linarith)
  have hw₁_y₁ : IsSubharmonicPhase w₁ y₁ (r / 2) :=
    hw₁.shift_ball (by
      intro z hz
      rw [Metric.mem_ball] at hz hy₁ ⊢
      exact ((dist_triangle z y₁ z₀).trans_lt (by linarith)).trans hrR)
  have hdisc_y₁ : (Real.pi * (r / 4) ^ 2) * a ^ 2 ≤ ∫ z in Metric.ball y₁ (r / 4), w₁ z ^ 2 := by
    rw [integral_ball_eq_polar y₁ (by positivity) (g := fun z => w₁ z ^ 2) ((hw₁.continuousOn.mono (hcb_y₁_sub.trans hcb_sub_R)).pow 2)]
    have hpt : ∀ ρ ∈ Set.Icc (0 : ℝ) (r / 4),
        2 * Real.pi * a ^ 2 * ρ ≤
          ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w₁ (y₁ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 := by
      intro ρ hρ
      rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
      · simp
      · have hsq := hw₁_y₁.circleMeanSq_ge hρ0 (by linarith [hρ.2] : ρ < r / 2)
        have ha2 : a ^ 2 ≤ w₁ y₁ ^ 2 := pow_le_pow_left₀ ha.le hwa 2
        have hcm : 2 * Real.pi * a ^ 2 ≤ circleMeanSq w₁ y₁ ρ := by
          rw [← div_eq_inv_mul, le_div_iff₀ h2pi_pos] at hsq
          nlinarith
        unfold circleMeanSq at hcm
        nlinarith
    have hint_rhs : IntervalIntegrable (fun ρ =>
        ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w₁ (y₁ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        volume 0 (r / 4) := by
      have hmaps : MapsTo (fun p : ℝ × ℝ => y₁ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc 0 (r / 4) ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.closedBall y₁ (r / 4)) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact h2
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          p.1 * w₁ (y₁ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
          ((volume.restrict (Set.Ioc 0 (r / 4))).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact ((continuous_fst.continuousOn.mul
          (((hw₁.continuousOn.mono (hcb_y₁_sub.trans hcb_sub_R)).pow 2).comp (by fun_prop) hmaps)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
      rw [intervalIntegral.integral_of_le h2pi_pos.le, ← MeasureTheory.integral_const_mul]
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ r / 4)
      ((by fun_prop : Continuous (fun ρ : ℝ => 2 * Real.pi * a ^ 2 * ρ)).intervalIntegrable 0 (r / 4)) hint_rhs hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hint_id : (∫ ρ in (0 : ℝ)..(r / 4), ρ) = (r / 4) ^ 2 / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
        (fun s _ => by have h := (hasDerivAt_pow 2 s).div_const 2; convert h using 1; ring)
        (continuous_id.intervalIntegrable 0 (r / 4))
      rw [hftc]; ring
    rw [hint_id] at hmono
    linarith
  have hdisc_mono : (∫ z in Metric.ball y₁ (r / 4), w₁ z ^ 2) ≤
      ∫ z in Metric.ball z₀ (r / 2), w₁ z ^ 2 := by
    have hint_z0 : IntegrableOn (fun z => w₁ z ^ 2) (Metric.ball z₀ (r / 2)) volume :=
      (((hw₁.continuousOn.mono hcb_sub_R).pow 2).integrableOn_compact
        (isCompact_closedBall z₀ (r / 2))).mono_set Metric.ball_subset_closedBall
    exact MeasureTheory.setIntegral_mono_set hint_z0
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hsub_ball.eventuallyLE
  have hdisc_z0_upper : (∫ z in Metric.ball z₀ (r / 2), w₁ z ^ 2) ≤
      (r ^ 2 / 8) * circleMeanSq w₁ z₀ (r / 2) := by
    rw [integral_ball_eq_polar z₀ (half_pos hr0) (g := fun z => w₁ z ^ 2) ((hw₁.continuousOn.mono hcb_sub_R).pow 2)]
    have hpt : ∀ ρ ∈ Set.Icc (0 : ℝ) (r / 2),
        ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w₁ (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 ≤
          ρ * circleMeanSq w₁ z₀ (r / 2) := by
      intro ρ hρ
      rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
      · simp
      · exact mul_le_mul_of_nonneg_left (hw₁.circleMeanSq_mono hρ0 hρ.2 (by linarith)) hρ0.le
    have hint_lhs : IntervalIntegrable (fun ρ =>
        ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w₁ (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        volume 0 (r / 2) := by
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc 0 (r / 2) ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.closedBall z₀ (r / 2)) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact h2
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          p.1 * w₁ (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
          ((volume.restrict (Set.Ioc 0 (r / 2))).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact ((continuous_fst.continuousOn.mul
          (((hw₁.continuousOn.mono hcb_sub_R).pow 2).comp (by fun_prop) hmaps)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hr0).le]
      refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
      rw [intervalIntegral.integral_of_le h2pi_pos.le, ← MeasureTheory.integral_const_mul]
    have hmono := intervalIntegral.integral_mono_on (half_pos hr0).le hint_lhs
      ((by fun_prop : Continuous (fun ρ : ℝ => ρ * circleMeanSq w₁ z₀ (r / 2))).intervalIntegrable 0 (r / 2)) hpt
    rw [intervalIntegral.integral_mul_const] at hmono
    have hint_id : (∫ ρ in (0 : ℝ)..(r / 2), ρ) = r ^ 2 / 8 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
        (fun s _ => by have h := (hasDerivAt_pow 2 s).div_const 2; convert h using 1; ring)
        (continuous_id.intervalIntegrable 0 (r / 2))
      rw [hftc]; ring
    rw [hint_id] at hmono
    exact hmono
  have hm_half : (Real.pi / 2) * a ^ 2 ≤ circleMeanSq w₁ z₀ (r / 2) := by
    have hcomb : (Real.pi * (r / 4) ^ 2) * a ^ 2 ≤ (r ^ 2 / 8) * circleMeanSq w₁ z₀ (r / 2) :=
      hdisc_y₁.trans (hdisc_mono.trans hdisc_z0_upper)
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
    nlinarith
  -- Step 2: On every circle `s ∈ [r/2, r]`, `w₂` is positive somewhere (by max principle), so `w₁`
  -- vanishes at some `θ₀`, hence `poincare_interval_zero_left` on `w₁_ε` gives
  -- `m_{w₁_ε}(s) ≤ 2 π² s e_{w₁_ε}(s)`! Pass `ε ↓ 0`!
  have hpoinc : ∀ s ∈ Set.Icc (r / 2) r,
      circleMeanSq w₁ z₀ s ≤ 2 * Real.pi ^ 2 * s * circleEnergyDensity w₁ z₀ s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hsR : s < R := lt_of_le_of_lt hs.2 hrR
    have hy₂_s : y₂ ∈ Metric.ball z₀ s := Metric.ball_subset_ball (by linarith [hs.1]) hy₂
    obtain ⟨θ₀, _, hθ₀_pos⟩ := hw₂.max_principle_pos hs0 hsR ⟨y₂, hy₂_s, hw₂_pos⟩
    have hzθ₀_ball : z₀ + (s : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hsR
    have hw₁_zero : w₁ (z₀ + (s : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0 :=
      (mul_eq_zero.mp (hdisj _ hzθ₀_ball)).resolve_right hθ₀_pos.ne'
    have hreg_p : ∀ ε, 0 < ε →
        circleMeanSq (regPhase ε w₁) z₀ s ≤ 2 * Real.pi ^ 2 * s * circleEnergyDensity (regPhase ε w₁) z₀ s := by
      intro ε hε
      obtain ⟨hcd, hbounds, _, _⟩ := hw₁.reg_properties hε
      let f : ℝ → ℝ := fun θ => regPhase ε w₁ (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      let f' : ℝ → ℝ := fun θ =>
        s * (-Real.sin θ * partialX (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             Real.cos θ * partialY (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hf_per : Function.Periodic f (2 * Real.pi) := fun θ => by
        dsimp [f]
        have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]
          have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
            simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
          rw [h2pi, mul_one]
        rw [hexp]
      have hf'_per : Function.Periodic f' (2 * Real.pi) := fun θ => by
        dsimp [f']
        have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]
          have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
            simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
          rw [h2pi, mul_one]
        rw [hexp, Real.sin_add_two_pi, Real.cos_add_two_pi]
      have hf_d : ∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), HasDerivAt f (f' θ) θ := fun θ _ => by
        have hz : z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hsR
        exact hasDerivAt_polar_angular ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num))
      have hf'_c : ContinuousOn f' (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) := by
        have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w₁)) (Metric.ball z₀ R) := fun z hz =>
          ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
        have hvx_c : ContinuousOn (partialX (regPhase ε w₁)) (Metric.ball z₀ R) :=
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
        have hvy_c : ContinuousOn (partialY (regPhase ε w₁)) (Metric.ball z₀ R) :=
          ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
        have hmaps : MapsTo (fun θ : ℝ => z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hsR
        exact continuousOn_const.mul
          ((Real.continuous_sin.neg.continuousOn.mul (hvx_c.comp (by fun_prop) hmaps)).add
           (Real.continuous_cos.continuousOn.mul (hvy_c.comp (by fun_prop) hmaps)))
      have hf0 : f θ₀ = 0 := by
        dsimp [f, regPhase, smoothPosApprox]
        rw [hw₁_zero, if_pos hε.le]
      have hp := poincare_interval_zero_left (by linarith : θ₀ ≤ θ₀ + 2 * Real.pi) hf_d hf'_c hf0
      have hper1 : (∫ θ in θ₀..(θ₀ + 2 * Real.pi), f θ ^ 2) = circleMeanSq (regPhase ε w₁) z₀ s := by
        have h1 := (show Function.Periodic (fun θ => f θ ^ 2) (2 * Real.pi) from fun θ => by dsimp; rw [hf_per θ]).intervalIntegral_add_eq θ₀ 0
        simpa [zero_add, circleMeanSq, f] using h1
      have hper2 : (∫ θ in θ₀..(θ₀ + 2 * Real.pi), f' θ ^ 2) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f' θ ^ 2 := by
        have h1 := (show Function.Periodic (fun θ => f' θ ^ 2) (2 * Real.pi) from fun θ => by dsimp; rw [hf'_per θ]).intervalIntegral_add_eq θ₀ 0
        simpa [zero_add] using h1
      rw [hper1, hper2] at hp
      have hcoef : ((θ₀ + 2 * Real.pi - θ₀) ^ 2 / 2 : ℝ) = 2 * Real.pi ^ 2 := by ring
      rw [hcoef] at hp
      -- Pointwise `f'(θ)² ≤ s² * phaseGradSq (regPhase ε w₁)`!
      have hpt_f' : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          f' θ ^ 2 ≤ s ^ 2 * phaseGradSq (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        intro θ _
        have hz : z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hsR
        set z : ℂ := z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hphase_eq : phaseGradSq (regPhase ε w₁) z = gradSqReal (regPhase ε w₁) z := by
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase ε w₁ z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
            have hmin : IsLocalMin (regPhase ε w₁) z := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds u hu).1
            change (0 : ℝ) = gradSqReal (regPhase ε w₁) z
            rw [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]; simp
        rw [hphase_eq, gradSqReal]
        have hid := polar_grad_sq_eq θ
          (partialX (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (partialY (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        dsimp [f']
        have hnn_rad : 0 ≤ (Real.cos θ * partialX (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            Real.sin θ * partialY (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg s]
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w₁)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hvx_c : ContinuousOn (partialX (regPhase ε w₁)) (Metric.ball z₀ R) :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
      have hvy_c : ContinuousOn (partialY (regPhase ε w₁)) (Metric.ball z₀ R) :=
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
      have hmaps0 : MapsTo (fun θ : ℝ => z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hsR
      have hi_f' : IntervalIntegrable (fun θ => f' θ ^ 2) volume 0 (2 * Real.pi) :=
        (((continuousOn_const.mul ((Real.continuous_sin.neg.continuousOn.mul (hvx_c.comp (by fun_prop) hmaps0)).add
          (Real.continuous_cos.continuousOn.mul (hvy_c.comp (by fun_prop) hmaps0)))).pow 2)).intervalIntegrable_of_Icc h2pi_pos.le
      have hi_g : IntervalIntegrable (fun θ =>
          s ^ 2 * phaseGradSq (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          volume 0 (2 * Real.pi) := by
        have hgs_c : ContinuousOn (gradSqReal (regPhase ε w₁)) (Metric.ball z₀ R) :=
          (hvx_c.pow 2).add (hvy_c.pow 2)
        have hc : ContinuousOn (fun θ : ℝ =>
            s ^ 2 * phaseGradSq (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            (Set.Icc 0 (2 * Real.pi)) := by
          refine ((continuousOn_const (c := s ^ 2)).mul (hgs_c.comp (by fun_prop) hmaps0)).congr (fun θ hθ => ?_)
          congr 1
          have hz := hmaps0 hθ
          set z : ℂ := z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase ε w₁ z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
            have hmin : IsLocalMin (regPhase ε w₁) z := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds u hu).1
            dsimp only [Function.comp_def]
            change (0 : ℝ) = gradSqReal (regPhase ε w₁) z
            rw [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]; simp
        exact hc.intervalIntegrable_of_Icc h2pi_pos.le
      have hmono := intervalIntegral.integral_mono_on h2pi_pos.le hi_f' hi_g hpt_f'
      rw [intervalIntegral.integral_const_mul] at hmono
      unfold circleEnergyDensity
      nlinarith [sq_nonneg Real.pi]
    have hlim_l := (hw₁.reg_tendsto_all hs0 hsR).2.1
    have hlim_r := (tendsto_const_nhds (x := 2 * Real.pi ^ 2 * s)).mul (hw₁.reg_tendsto_all hs0 hsR).2.2.1
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (Filter.eventually_of_mem self_mem_nhdsWithin hreg_p)
  -- Step 3: Integrate `circleEnergyDensity w₁ z₀ s ≥ (π/2) a² / (2 π² r) = a² / (4 π r)` over `[r/2, r]`!
  have hint_0r := (hw₁.reg_tendsto_all hr0 hrR).2.2.2.2
  have hint_0h : IntervalIntegrable (circleEnergyDensity w₁ z₀) volume 0 (r / 2) :=
    hint_0r.mono_set (by
      rw [Set.uIcc_of_le (half_pos hr0).le, Set.uIcc_of_le hr0.le]
      exact fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩)
  have hint_hr : IntervalIntegrable (circleEnergyDensity w₁ z₀) volume (r / 2) r :=
    hint_0r.mono_set (by
      rw [Set.uIcc_of_le (by linarith : r / 2 ≤ r), Set.uIcc_of_le hr0.le]
      exact fun x hx => ⟨(half_pos hr0).le.trans hx.1, hx.2⟩)
  have hpt_s : ∀ s ∈ Set.Icc (r / 2) r,
      a ^ 2 / (4 * Real.pi * r) ≤ circleEnergyDensity w₁ z₀ s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h1 := hpoinc s hs
    have h2 := hm_half.trans (hw₁.circleMeanSq_mono (half_pos hr0) hs.1 (lt_of_le_of_lt hs.2 hrR))
    have h3 : (Real.pi / 2) * a ^ 2 ≤ 2 * Real.pi ^ 2 * r * circleEnergyDensity w₁ z₀ s := by
      have hced_nn : 0 ≤ circleEnergyDensity w₁ z₀ s :=
        mul_nonneg hs0.le (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      have hmul : 2 * Real.pi ^ 2 * s * circleEnergyDensity w₁ z₀ s ≤
          2 * Real.pi ^ 2 * r * circleEnergyDensity w₁ z₀ s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 (by positivity)) hced_nn
      linarith
    rw [div_le_iff₀ (by positivity : 0 < 4 * Real.pi * r)]
    nlinarith [Real.pi_pos]
  have hmono_int := intervalIntegral.integral_mono_on (by linarith : r / 2 ≤ r)
    (intervalIntegrable_const (μ := volume)) hint_hr hpt_s
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono_int
  have hcalc : (r - r / 2) * (a ^ 2 / (4 * Real.pi * r)) = (1 / (8 * Real.pi)) * a ^ 2 := by
    field_simp [hr0.ne', Real.pi_pos.ne']; ring
  have hnn_0h : 0 ≤ ∫ s in (0 : ℝ)..(r / 2), circleEnergyDensity w₁ z₀ s :=
    intervalIntegral.integral_nonneg (half_pos hr0).le (fun s hs =>
      mul_nonneg hs.1 (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _)))
  unfold dirichletEnergy
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0h hint_hr]
  linarith

/-! ### Part 5: Open-Set Wirtinger Inequality & Lemma 4.1(b) (Multiphase & 1-Phase Growth) -/

/-- **Open-Subset 1D Wirtinger Inequality:**
    If `f : ℝ → ℝ` is `C¹` and nonnegative on `[a₀, b₀]` with `f a₀ = f b₀ = 0`, and its positivity
    set `U = {t ∈ (a₀, b₀) : 0 < f t}` has Lebesgue measure `≤ θ` (`0 < θ`), then
    `∫_{a₀}^{b₀} f(t)² dt ≤ (θ / π)² * ∫_{a₀}^{b₀} f'(t)² dt`. -/
theorem wirtinger_open_subset_interval {a₀ b₀ θ : ℝ} (hab : a₀ < b₀) (hθ : 0 < θ)
    {f f' : ℝ → ℝ}
    (hf_nn : ∀ t ∈ Set.Icc a₀ b₀, 0 ≤ f t)
    (hf : ∀ t ∈ Set.Icc a₀ b₀, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a₀ b₀))
    (hfa : f a₀ = 0) (hfb : f b₀ = 0)
    (hmeas : MeasureTheory.volume.real {t ∈ Set.Ioo a₀ b₀ | 0 < f t} ≤ θ) :
    (∫ t in a₀..b₀, f t ^ 2) ≤ (θ / Real.pi) ^ 2 * (∫ t in a₀..b₀, f' t ^ 2) := by
  have hf_cont : ContinuousOn f (Set.Icc a₀ b₀) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  let U : Set ℝ := {t ∈ Set.Ioo a₀ b₀ | 0 < f t}
  have hU_open : IsOpen U := by
    have h1 : IsOpen (Set.Ioo a₀ b₀ ∩ f ⁻¹' Set.Ioi 0) :=
      (hf_cont.mono Set.Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    convert h1 using 1; ext t; simp [U]
  have hU_sub : U ⊆ Set.Ioo a₀ b₀ := fun _ ht => ht.1
  -- Connected components of `U` are open intervals `(l, u)` with `f l = f u = 0` and `u - l ≤ θ`!
  let ι := {S : Set ℝ // ∃ x ∈ U, S = connectedComponentIn U x}
  have hcomp_Ioo : ∀ S : ι, ∃ l u : ℝ,
      a₀ ≤ l ∧ l < u ∧ u ≤ b₀ ∧ S.1 = Set.Ioo l u ∧ f l = 0 ∧ f u = 0 ∧ u - l ≤ θ := by
    rintro ⟨S, x, hxU, rfl⟩
    have hS_open : IsOpen (connectedComponentIn U x) := hU_open.connectedComponentIn
    have hS_sub : connectedComponentIn U x ⊆ U := connectedComponentIn_subset U x
    have hS_ne : (connectedComponentIn U x).Nonempty := ⟨x, mem_connectedComponentIn hxU⟩
    have hS_bdd_below : BddBelow (connectedComponentIn U x) :=
      ⟨a₀, fun y hy => (hU_sub (hS_sub hy)).1.le⟩
    have hS_bdd_above : BddAbove (connectedComponentIn U x) :=
      ⟨b₀, fun y hy => (hU_sub (hS_sub hy)).2.le⟩
    set l : ℝ := sInf (connectedComponentIn U x)
    set u : ℝ := sSup (connectedComponentIn U x)
    have hl_ge : a₀ ≤ l := le_csInf hS_ne (fun y hy => (hU_sub (hS_sub hy)).1.le)
    have hu_le : u ≤ b₀ := csSup_le hS_ne (fun y hy => (hU_sub (hS_sub hy)).2.le)
    have hl_lt_x : l < x := by
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hS_open x (mem_connectedComponentIn hxU)
      have hmem : x - δ / 2 ∈ connectedComponentIn U x :=
        hδ (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
      exact lt_of_le_of_lt (csInf_le hS_bdd_below hmem) (by linarith)
    have hx_lt_u : x < u := by
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hS_open x (mem_connectedComponentIn hxU)
      have hmem : x + δ / 2 ∈ connectedComponentIn U x :=
        hδ (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
      exact lt_of_lt_of_le (by linarith) (le_csSup hS_bdd_above hmem)
    have hS_eq : connectedComponentIn U x = Set.Ioo l u := by
      ext y
      constructor
      · intro hy
        obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hS_open y hy
        have h1 : y - δ / 2 ∈ connectedComponentIn U x :=
          hδ (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
        have h2 : y + δ / 2 ∈ connectedComponentIn U x :=
          hδ (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
        exact ⟨lt_of_le_of_lt (csInf_le hS_bdd_below h1) (by linarith),
               lt_of_lt_of_le (by linarith) (le_csSup hS_bdd_above h2)⟩
      · rintro ⟨hly, hyu⟩
        obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hS_ne hly
        obtain ⟨y₂, hy₂, hyu_lt⟩ := exists_lt_of_lt_csSup hS_ne hyu
        exact isPreconnected_connectedComponentIn.ordConnected.out hy₁ hy₂ ⟨hy₁_lt.le, hyu_lt.le⟩
    have hl_notU : l ∉ U := by
      intro hlU
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hU_open l hlU
      obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : l < l + δ / 2)
      have hy_ball : y ∈ Metric.ball l δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd_below hyS))]
        linarith
      have hconn_ball : IsPreconnected (Metric.ball l δ) := (convex_ball l δ).isPreconnected
      have hball_sub : Metric.ball l δ ⊆ connectedComponentIn U x := by
        have h1 : connectedComponentIn U x = connectedComponentIn U y :=
          connectedComponentIn_eq hyS
        rw [h1]
        exact hconn_ball.subset_connectedComponentIn hy_ball hδ
      have hmem : l - δ / 2 ∈ connectedComponentIn U x :=
        hball_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
      linarith [csInf_le hS_bdd_below hmem]
    have hu_notU : u ∉ U := by
      intro huU
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hU_open u huU
      obtain ⟨y, hyS, hygt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : u - δ / 2 < u)
      have hy_ball : y ∈ Metric.ball u δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd_above hyS))]
        linarith
      have hconn_ball : IsPreconnected (Metric.ball u δ) := (convex_ball u δ).isPreconnected
      have hball_sub : Metric.ball u δ ⊆ connectedComponentIn U x := by
        have h1 : connectedComponentIn U x = connectedComponentIn U y :=
          connectedComponentIn_eq hyS
        rw [h1]
        exact hconn_ball.subset_connectedComponentIn hy_ball hδ
      have hmem : u + δ / 2 ∈ connectedComponentIn U x :=
        hball_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
      linarith [le_csSup hS_bdd_above hmem]
    have hfl : f l = 0 := by
      rcases eq_or_lt_of_le hl_ge with heq | hl_gt
      · rw [← heq]; exact hfa
      · have hle : f l ≤ 0 := by
          by_contra hpos; push_neg at hpos
          exact hl_notU ⟨⟨hl_gt, lt_of_lt_of_le (lt_trans hl_lt_x hx_lt_u) hu_le⟩, hpos⟩
        exact le_antisymm hle (hf_nn l ⟨hl_ge, (lt_trans hl_lt_x hx_lt_u).le.trans hu_le⟩)
    have hfu : f u = 0 := by
      rcases eq_or_lt_of_le hu_le with heq | hu_lt
      · rw [heq]; exact hfb
      · have hle : f u ≤ 0 := by
          by_contra hpos; push_neg at hpos
          exact hu_notU ⟨⟨lt_of_le_of_lt hl_ge (lt_trans hl_lt_x hx_lt_u), hu_lt⟩, hpos⟩
        exact le_antisymm hle (hf_nn u ⟨hl_ge.trans (lt_trans hl_lt_x hx_lt_u).le, hu_le⟩)
    have hlen : u - l ≤ θ := by
      have hvol_le : volume (Set.Ioo l u) ≤ volume U := by
        rw [← hS_eq]; exact measure_mono hS_sub
      have hfin_U : volume U ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hU_sub)
      have hr1 : volume.real (Set.Ioo l u) ≤ volume.real U :=
        ENNReal.toReal_mono hfin_U hvol_le
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hr1
      exact hr1.trans hmeas
    exact ⟨l, u, hl_ge, lt_trans hl_lt_x hx_lt_u, hu_le, hS_eq, hfl, hfu, hlen⟩
  -- Pairwise disjointness & countability of `ι`:
  have hdisj_ι : Pairwise (fun S₁ S₂ : ι => Disjoint S₁.1 S₂.1) := by
    intro S₁ S₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases S₁.2 with ⟨x₁, _, hS₁⟩
    rcases S₂.2 with ⟨x₂, _, hS₂⟩
    have heq1 : connectedComponentIn U x₁ = connectedComponentIn U y :=
      connectedComponentIn_eq (hS₁ ▸ hy₁)
    have heq2 : connectedComponentIn U x₂ = connectedComponentIn U y :=
      connectedComponentIn_eq (hS₂ ▸ hy₂)
    apply hne
    exact Subtype.ext (by rw [hS₁, hS₂, heq1, heq2])
  have hcount_ι : Countable ι := by
    have hex_rat : ∀ S : ι, ∃ q : ℚ, (q : ℝ) ∈ S.1 := fun S => by
      obtain ⟨l, u, _, hlu, _, hSeq, _, _, _⟩ := hcomp_Ioo S
      obtain ⟨q, hql, hqu⟩ := exists_rat_btwn hlu
      exact ⟨q, hSeq ▸ ⟨hql, hqu⟩⟩
    choose g hg using hex_rat
    refine Function.Injective.countable (f := g) ?_
    intro S₁ S₂ hge
    by_contra hne
    have hdj := hdisj_ι hne
    exact Set.disjoint_left.mp hdj (hg S₁) (hge ▸ hg S₂)
  have hU_eq : U = ⋃ S : ι, S.1 := by
    ext x
    constructor
    · intro hxU
      exact Set.mem_iUnion.mpr ⟨⟨connectedComponentIn U x, x, hxU, rfl⟩, mem_connectedComponentIn hxU⟩
    · intro hx
      obtain ⟨⟨S, y, _, rfl⟩, hy⟩ := Set.mem_iUnion.mp hx
      exact connectedComponentIn_subset U y hy
  have hmeas_S : ∀ S : ι, MeasurableSet S.1 := fun S => by
    obtain ⟨l, u, _, _, _, hSeq, _, _, _⟩ := hcomp_Ioo S
    rw [hSeq]; exact measurableSet_Ioo
  -- Integrability on `U ⊆ (a₀, b₀)`:
  have hint_f2_Icc : IntegrableOn (fun t => f t ^ 2) (Set.Icc a₀ b₀) volume :=
    (hf_cont.pow 2).integrableOn_compact isCompact_Icc
  have hint_f'2_Icc : IntegrableOn (fun t => f' t ^ 2) (Set.Icc a₀ b₀) volume :=
    (hf'.pow 2).integrableOn_compact isCompact_Icc
  have hint_f2_U : IntegrableOn (fun t => f t ^ 2) (⋃ S : ι, S.1) volume :=
    hint_f2_Icc.mono_set (hU_eq ▸ hU_sub.trans Set.Ioo_subset_Icc_self)
  have hint_f'2_U : IntegrableOn (fun t => f' t ^ 2) (⋃ S : ι, S.1) volume :=
    hint_f'2_Icc.mono_set (hU_eq ▸ hU_sub.trans Set.Ioo_subset_Icc_self)
  -- `∫_{a₀}^{b₀} f² = ∫_U f²` because `f = 0` on `(a₀, b₀) \ U`!
  have hI_eq_U : (∫ t in a₀..b₀, f t ^ 2) = ∫ t in U, f t ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hsplit := MeasureTheory.setIntegral_union (s := U) (t := Set.Ioo a₀ b₀ \ U)
      disjoint_sdiff_self_right (measurableSet_Ioo.diff hU_open.measurableSet)
      (hint_f2_Icc.mono_set (hU_sub.trans Set.Ioo_subset_Icc_self))
      (hint_f2_Icc.mono_set (Set.diff_subset.trans Set.Ioo_subset_Icc_self))
    rw [Set.union_diff_cancel hU_sub] at hsplit
    have hzero : ∫ t in Set.Ioo a₀ b₀ \ U, f t ^ 2 = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun t ht => ?_)
      have hle : f t ≤ 0 := by
        by_contra hpos; push_neg at hpos
        exact ht.2 ⟨ht.1, hpos⟩
      have h0 : f t = 0 := le_antisymm hle (hf_nn t (Set.Ioo_subset_Icc_self ht.1))
      simp [h0]
    linarith
  -- Apply `wirtinger_interval` on each component `S ∈ ι` and sum!
  have hterm_le : ∀ S : ι,
      (∫ t in S.1, f t ^ 2) ≤ (θ / Real.pi) ^ 2 * (∫ t in S.1, f' t ^ 2) := by
    intro S
    obtain ⟨l, u, hla, hlu, hub, hSeq, hfl, hfu, hlen⟩ := hcomp_Ioo S
    rw [hSeq, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlu.le,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlu.le]
    have hsub_lu : Set.Icc l u ⊆ Set.Icc a₀ b₀ := fun t ht => ⟨hla.trans ht.1, ht.2.trans hub⟩
    have hw := wirtinger_interval hlu (fun t ht => hf t (hsub_lu ht)) (hf'.mono hsub_lu) hfl hfu
    have hpow : ((u - l) / Real.pi) ^ 2 ≤ (θ / Real.pi) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlen Real.pi_pos.le) 2
    have hnn_int : 0 ≤ ∫ t in l..u, f' t ^ 2 :=
      intervalIntegral.integral_nonneg hlu.le (fun _ _ => sq_nonneg _)
    exact hw.trans (mul_le_mul_of_nonneg_right hpow hnn_int)
  have hsum1 := MeasureTheory.hasSum_integral_iUnion hmeas_S hdisj_ι hint_f2_U
  have hsum2 := MeasureTheory.hasSum_integral_iUnion hmeas_S hdisj_ι hint_f'2_U
  have hle_U : (∫ t in U, f t ^ 2) ≤ (θ / Real.pi) ^ 2 * (∫ t in U, f' t ^ 2) := by
    rw [hU_eq, MeasureTheory.integral_iUnion hmeas_S hdisj_ι hint_f2_U,
      MeasureTheory.integral_iUnion hmeas_S hdisj_ι hint_f'2_U, ← tsum_mul_left]
    exact hsum1.summable.tsum_le_tsum hterm_le (hsum2.summable.mul_left _)
  have hU_le_all : (∫ t in U, f' t ^ 2) ≤ ∫ t in a₀..b₀, f' t ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact MeasureTheory.setIntegral_mono_set
      (hint_f'2_Icc.mono_set Set.Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hU_sub.eventuallyLE
  rw [hI_eq_U]
  exact hle_U.trans (mul_le_mul_of_nonneg_left hU_le_all (sq_nonneg _))

/-- Sum of positive angular measures of `k` pairwise disjoint phases on `∂B(z₀, r)` is `≤ 2π`. -/
theorem posAngleMeasure_sum_le {k : ℕ} {w : Fin k → ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : ∀ i, IsSubharmonicPhase (w i) z₀ R)
    (hdisj : ∀ i j, i ≠ j → ∀ z ∈ Metric.ball z₀ R, w i z * w j z = 0)
    (hr0 : 0 < r) (hrR : r < R) :
    (∑ i : Fin k, posAngleMeasure (w i) z₀ r) ≤ 2 * Real.pi := by
  let U : Fin k → Set ℝ := fun i =>
    {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
      0 < w i (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))}
  have hU_meas : ∀ i, MeasurableSet (U i) := fun i => by
    have hcont : ContinuousOn (fun θ : ℝ => w i (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (Set.Ioo 0 (2 * Real.pi)) :=
      (hw i).continuousOn.comp (by fun_prop) (fun θ _ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR)
    have hopen : IsOpen (Set.Ioo 0 (2 * Real.pi) ∩
        (fun θ : ℝ => w i (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ⁻¹' Set.Ioi 0) :=
      hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    have hopen' : IsOpen (U i) := by convert hopen using 1; ext θ; simp [U]
    exact hopen'.measurableSet
  have hU_disj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro θ hθi hθj
    have hz : z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
    have hprod := hdisj i j hij _ hz
    exact ne_of_gt (mul_pos hθi.2 hθj.2) hprod
  have hU_sub : (⋃ i : Fin k, U i) ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    Set.iUnion_subset (fun _ _ h => h.1)
  have hvol_eq : ∑ i : Fin k, volume (U i) = volume (⋃ i : Fin k, U i) :=
    ((measure_iUnion hU_disj hU_meas).trans (tsum_fintype _)).symm
  have hvol_le : volume (⋃ i : Fin k, U i) ≤ volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
    measure_mono hU_sub
  have hfin : ∀ i : Fin k, volume (U i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (fun _ h => h.1))
  unfold posAngleMeasure
  simp_rw [Measure.real]
  rw [← ENNReal.toReal_sum (fun i _ => hfin i), hvol_eq]
  have hfin_Ioo : volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have h1 := ENNReal.toReal_mono hfin_Ioo hvol_le
  rwa [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)] at h1

/-- Circle-slice Wirtinger energy inequality for a regularized phase `regPhase ε w`:
    whenever `w` vanishes somewhere on `∂B(z₀, r)` and `posAngleMeasure w z₀ r ≤ θ` (`0 < θ`),
    `I_{w_ε}(z₀, r) ≤ (θ * r / (2 π)) * e_{w_ε}(z₀, r)`. -/
theorem reg_circle_energy_flux_wirtinger {w : ℂ → ℝ} {z₀ : ℂ} {R r θ ε : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) (hθ : 0 < θ) (hε : 0 < ε)
    (hzero : ∃ θ₀ : ℝ, w (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0)
    (hmeas : posAngleMeasure w z₀ r ≤ θ) :
    dirichletEnergy (regPhase ε w) z₀ r ≤
      (θ * r / (2 * Real.pi)) * circleEnergyDensity (regPhase ε w) z₀ r := by
  obtain ⟨θ₀, hθ₀_zero⟩ := hzero
  obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
  have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
  have hflux := hcore.2.1 r hr0 hrR
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Define `f(φ) = w_ε(z₀ + r e^{iφ})`, `f'(φ) = ∂_φ f(φ)`, `g(φ) = r * ∂_r w_ε(z₀ + r e^{iφ})`.
  let f : ℝ → ℝ := fun φ => regPhase ε w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
  let f' : ℝ → ℝ := fun φ =>
    r * (-Real.sin φ * partialX (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) +
         Real.cos φ * partialY (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
  let g : ℝ → ℝ := fun φ =>
    r * (Real.cos φ * partialX (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) +
         Real.sin φ * partialY (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
  have hball_φ : ∀ φ : ℝ, z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := fun φ => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
    ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
  have hvx_c : ContinuousOn (partialX (regPhase ε w)) (Metric.ball z₀ R) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hvy_c : ContinuousOn (partialY (regPhase ε w)) (Metric.ball z₀ R) :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hcurve : Continuous (fun φ : ℝ => z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by fun_prop
  have hf_c : Continuous f := hcd.continuousOn.comp_continuous hcurve hball_φ
  have hf'_c : Continuous f' :=
    continuous_const.mul ((Real.continuous_sin.neg.mul (hvx_c.comp_continuous hcurve hball_φ)).add
      (Real.continuous_cos.mul (hvy_c.comp_continuous hcurve hball_φ)))
  have hg_c : Continuous g :=
    continuous_const.mul ((Real.continuous_cos.mul (hvx_c.comp_continuous hcurve hball_φ)).add
      (Real.continuous_sin.mul (hvy_c.comp_continuous hcurve hball_φ)))
  have h2pi_exp : ∀ φ : ℝ, Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := fun φ => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
  have hf_per : Function.Periodic f (2 * Real.pi) := fun φ => by dsimp [f]; rw [h2pi_exp]
  have hf'_per : Function.Periodic f' (2 * Real.pi) := fun φ => by
    dsimp [f']; rw [h2pi_exp, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hg_per : Function.Periodic g (2 * Real.pi) := fun φ => by
    dsimp [g]; rw [h2pi_exp, Real.sin_add_two_pi, Real.cos_add_two_pi]
  -- Measure of `{φ ∈ (θ₀, θ₀ + 2π) | 0 < f φ}` is `≤ posAngleMeasure w z₀ r ≤ θ` (by periodicity + `f ≤ w`)!
  have hmeas_shift : MeasureTheory.volume.real {φ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) | 0 < f φ} ≤ θ := by
    have hsub1 : {φ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) | 0 < f φ} ⊆
        {φ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} :=
      fun φ hφ => ⟨hφ.1, lt_of_lt_of_le hφ.2 (hbounds _ (hball_φ φ)).2⟩
    -- Prove `volume {φ ∈ Ioo θ₀ (θ₀ + 2π) | 0 < w(...)} = volume {φ ∈ Ioo 0 (2π) | 0 < w(...)}`
    -- via `∫ indicator` and `Function.Periodic.intervalIntegral_add_eq`!
    let ind : ℝ → ℝ := fun φ => if 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) then 1 else 0
    have hind_per : Function.Periodic ind (2 * Real.pi) := fun φ => by dsimp [ind]; rw [h2pi_exp]
    have hopen_set : IsOpen {φ : ℝ | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} :=
      isOpen_Ioi.preimage (hw.continuousOn.comp_continuous hcurve hball_φ)
    have hind_int_eq : ∀ a : ℝ,
        (∫ φ in a..(a + 2 * Real.pi), ind φ) =
          volume.real {φ ∈ Set.Ioo a (a + 2 * Real.pi) |
            0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := by
      intro a
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      have hS_eq : {φ ∈ Set.Ioo a (a + 2 * Real.pi) |
            0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} =
          Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := by
        ext φ; simp
      have hset_eq : (Set.Ioo a (a + 2 * Real.pi)).indicator ind =
          (Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))}).indicator (fun _ => (1 : ℝ)) := by
        ext φ
        by_cases h1 : φ ∈ Set.Ioo a (a + 2 * Real.pi)
        · by_cases h2 : 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
          · have h12 : φ ∈ Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := ⟨h1, h2⟩
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h12]; simp [ind, h2]
          · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun h => h2 h.2)]; simp [ind, h2]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h => h1 h.1)]
      rw [hS_eq, ← MeasureTheory.integral_indicator measurableSet_Ioo, hset_eq,
        MeasureTheory.integral_indicator (isOpen_Ioo.inter hopen_set).measurableSet,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have hvol_eq : volume.real {φ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) |
          0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} =
        posAngleMeasure w z₀ r := by
      rw [← hind_int_eq θ₀, hind_per.intervalIntegral_add_eq θ₀ 0, hind_int_eq 0, zero_add]
      rfl
    have hfin : volume {φ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) |
          0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono (fun _ h => h.1))
    exact (ENNReal.toReal_mono hfin (measure_mono hsub1)).trans (hvol_eq.le.trans hmeas)
  -- Apply `wirtinger_open_subset_interval` on `[θ₀, θ₀ + 2π]`, then `wirtinger_flux_le_energy`!
  have hf0 : f θ₀ = 0 := by dsimp [f, regPhase, smoothPosApprox]; rw [hθ₀_zero, if_pos hε.le]
  have hf2pi : f (θ₀ + 2 * Real.pi) = 0 := by rw [hf_per θ₀, hf0]
  have hwirt := wirtinger_open_subset_interval (by linarith : θ₀ < θ₀ + 2 * Real.pi) hθ
    (fun φ _ => (hbounds _ (hball_φ φ)).1)
    (fun φ _ => hasDerivAt_polar_angular ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (hball_φ φ))).differentiableAt (by norm_num)))
    hf'_c.continuousOn hf0 hf2pi hmeas_shift
  have hwf := wirtinger_flux_le_energy (by linarith : θ₀ ≤ θ₀ + 2 * Real.pi) hθ
    hf_c.continuousOn hf'_c.continuousOn hg_c.continuousOn hwirt
  -- Shift integrals back from `[θ₀, θ₀ + 2π]` to `[0, 2π]`!
  have hfg_eq : (∫ φ in θ₀..(θ₀ + 2 * Real.pi), f φ * g φ) =
      r * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        regPhase ε w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
          (Real.cos φ * partialX (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) +
           Real.sin φ * partialY (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) := by
    have hper := (show Function.Periodic (fun φ => f φ * g φ) (2 * Real.pi) from
      fun φ => by dsimp; rw [hf_per φ, hg_per φ]).intervalIntegral_add_eq θ₀ 0
    rw [hper, zero_add, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun φ _ => by dsimp [f, g]; ring)
  have he_eq : (∫ φ in θ₀..(θ₀ + 2 * Real.pi), (g φ ^ 2 + f' φ ^ 2)) =
      r * circleEnergyDensity (regPhase ε w) z₀ r := by
    have hper := (show Function.Periodic (fun φ => g φ ^ 2 + f' φ ^ 2) (2 * Real.pi) from
      fun φ => by dsimp; rw [hg_per φ, hf'_per φ]).intervalIntegral_add_eq θ₀ 0
    rw [hper, zero_add]
    unfold circleEnergyDensity
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun φ _ => ?_)
    have hz := hball_φ φ
    set z : ℂ := z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    have hphase_eq : phaseGradSq (regPhase ε w) z = gradSqReal (regPhase ε w) z := by
      unfold phaseGradSq; split_ifs with hpos
      · rfl
      · have hv0 : regPhase ε w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
        have hmin : IsLocalMin (regPhase ε w) z := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
          rw [hv0]; exact (hbounds u hu).1
        simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
    rw [hphase_eq, gradSqReal]
    have hid := polar_grad_sq_eq φ (partialX (regPhase ε w) z) (partialY (regPhase ε w) z)
    dsimp [g, f']
    linear_combination r ^ 2 * hid
  rw [hfg_eq, he_eq] at hwf
  have hcomb : dirichletEnergy (regPhase ε w) z₀ r ≤
      (θ / (2 * Real.pi)) * (r * circleEnergyDensity (regPhase ε w) z₀ r) :=
    hflux.trans hwf
  have hrew : (θ / (2 * Real.pi)) * (r * circleEnergyDensity (regPhase ε w) z₀ r) =
      (θ * r / (2 * Real.pi)) * circleEnergyDensity (regPhase ε w) z₀ r := by ring
  linarith

/-- Circle-slice Wirtinger energy inequality for `w` itself (taking `ε ↓ 0`). -/
theorem circle_energy_flux_wirtinger {w : ℂ → ℝ} {z₀ : ℂ} {R r θ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) (hθ : 0 < θ)
    (hzero : ∃ θ₀ : ℝ, w (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0)
    (hmeas : posAngleMeasure w z₀ r ≤ θ) :
    dirichletEnergy w z₀ r ≤ (θ * r / (2 * Real.pi)) * circleEnergyDensity w z₀ r := by
  have hlim_l := (hw.reg_tendsto_all hr0 hrR).2.2.2.1
  have hlim_r := (tendsto_const_nhds (x := θ * r / (2 * Real.pi))).mul (hw.reg_tendsto_all hr0 hrR).2.2.1
  exact le_of_tendsto_of_tendsto hlim_l hlim_r
    (Filter.eventually_of_mem self_mem_nhdsWithin (fun ε hε =>
      reg_circle_energy_flux_wirtinger hw hr0 hrR hθ hε hzero hmeas))

/-- **Lemma 4.1(b) — Single-Phase Linear Energy Growth (used in Prop 4.3 intermediate phase):**
    If `w₁, w₂` are disjoint `IsSubharmonicPhase`s on `B(z₀, R)`, `0 < r₁ ≤ r₂ < R`,
    `0 < I_{w₁}(z₀, r₁)`, and `w₂` is positive somewhere in `B(z₀, r₁)`, then
    `(r₂ / r₁) * I_{w₁}(z₀, r₁) ≤ I_{w₁}(z₀, r₂)`. -/
theorem lemma_4_1_b_one_phase_growth {w₁ w₂ : ℂ → ℝ} {z₀ : ℂ} {R r₁ r₂ : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hdisj : ∀ z ∈ Metric.ball z₀ R, w₁ z * w₂ z = 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ < R)
    (hI₁ : 0 < dirichletEnergy w₁ z₀ r₁)
    (hw₂_pos : ∃ y ∈ Metric.ball z₀ r₁, 0 < w₂ y) :
    (r₂ / r₁) * dirichletEnergy w₁ z₀ r₁ ≤ dirichletEnergy w₁ z₀ r₂ := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- For all sufficiently small `ε > 0`, `I_{w₁_ε}(r₁) > 0`, and on `[r₁, r₂]`,
  -- `d/dr (log(I_{w₁_ε}(r) / r)) ≥ 0` because `r e_{w₁_ε}(r) ≥ I_{w₁_ε}(r)`!
  have hlim₁ := (hw₁.reg_tendsto_all hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)).2.2.2.1
  have hlim₂ := (hw₁.reg_tendsto_all (lt_of_lt_of_le hr₁ hr₁₂) hr₂R).2.2.2.1
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < dirichletEnergy (regPhase ε w₁) z₀ r₁ :=
    hlim₁.eventually (Ioi_mem_nhds hI₁)
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hlim₁) hlim₂ ?_
  filter_upwards [self_mem_nhdsWithin, hev_pos] with ε hε hIε_pos
  obtain ⟨hcd, hbounds, _, hlap⟩ := hw₁.reg_properties hε
  have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
  have hIε_pos_all : ∀ r ∈ Set.Icc r₁ r₂, 0 < dirichletEnergy (regPhase ε w₁) z₀ r := by
    intro r hr
    -- `dirichletEnergy (regPhase ε w₁) z₀` is monotone on `[r₁, r₂]` since its deriv is `≥ 0`!
    have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε w₁) z₀ s) (Set.Icc r₁ r₂) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
      · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ hs.1) (lt_of_le_of_lt hs.2 hr₂R)).continuousAt.continuousWithinAt
      · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ (interior_subset hs).1)
          (lt_of_le_of_lt (interior_subset hs).2 hr₂R)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsm := interior_subset hs
        rw [(hcore.2.2.2 s (lt_of_lt_of_le hr₁ hsm.1) (lt_of_le_of_lt hsm.2 hr₂R)).deriv]
        unfold circleEnergyDensity
        exact mul_nonneg (hr₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
    exact lt_of_lt_of_le hIε_pos (hmono ⟨le_rfl, hr₁₂⟩ hr hr.1)
  -- `g(r) := log(I_{w₁_ε}(r)) - log r` is monotone on `[r₁, r₂]`!
  let g : ℝ → ℝ := fun r => Real.log (dirichletEnergy (regPhase ε w₁) z₀ r) - Real.log r
  have hg_d : ∀ r ∈ Set.Icc r₁ r₂,
      HasDerivAt g (circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r - r⁻¹) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr.1
    exact ((hcore.2.2.2 r hr0 (lt_of_le_of_lt hr.2 hr₂R)).log (hIε_pos_all r hr).ne').sub
      (Real.hasDerivAt_log hr0.ne')
  have hg_mono : MonotoneOn g (Set.Icc r₁ r₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
    · exact fun r hr => (hg_d r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hg_d r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hrm := interior_subset hr
      have hr0 : 0 < r := lt_of_lt_of_le hr₁ hrm.1
      have hrR : r < R := lt_of_le_of_lt hrm.2 hr₂R
      rw [(hg_d r hrm).deriv]
      -- Find zero of `w₁` on `∂B(z₀, r)` via `hw₂.max_principle_pos`!
      rcases hw₂_pos with ⟨y, hy, hypos⟩
      obtain ⟨θ₀, _, hθ₀_pos⟩ := hw₂.max_principle_pos hr0 hrR ⟨y, Metric.ball_subset_ball hrm.1 hy, hypos⟩
      have hz_ball : z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
      have hw₁_0 : w₁ (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0 :=
        (mul_eq_zero.mp (hdisj _ hz_ball)).resolve_right hθ₀_pos.ne'
      have hmeas_2pi : posAngleMeasure w₁ z₀ r ≤ 2 * Real.pi := by
        unfold posAngleMeasure
        rw [Measure.real]
        have hfin : volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
        exact (ENNReal.toReal_mono hfin (measure_mono (fun _ h => h.1))).trans_eq
          (by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h2pi_pos.le])
      have hwirt := reg_circle_energy_flux_wirtinger hw₁ hr0 hrR h2pi_pos hε ⟨θ₀, hw₁_0⟩ hmeas_2pi
      have hsimp : 2 * Real.pi * r / (2 * Real.pi) = r := by field_simp [Real.pi_pos.ne']
      rw [hsimp] at hwirt
      have hIp := hIε_pos_all r hrm
      have hdiv : r⁻¹ ≤ circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r := by
        rw [inv_eq_one_div, div_le_div_iff₀ hr0 hIp]; linarith
      linarith
  have hle := hg_mono ⟨le_rfl, hr₁₂⟩ ⟨hr₁₂, le_rfl⟩ hr₁₂
  dsimp [g] at hle
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have hI₂_pos : 0 < dirichletEnergy (regPhase ε w₁) z₀ r₂ := hIε_pos_all r₂ ⟨hr₁₂, le_rfl⟩
  have hlog : Real.log ((r₂ / r₁) * dirichletEnergy (regPhase ε w₁) z₀ r₁) ≤
      Real.log (dirichletEnergy (regPhase ε w₁) z₀ r₂) := by
    rw [Real.log_mul (div_pos hr₂ hr₁).ne' hIε_pos.ne', Real.log_div hr₂.ne' hr₁.ne']
    linarith
  exact (Real.log_le_log_iff (by positivity) hI₂_pos).mp hlog

/-- **Lemma 4.1(b) — Full Planar Multiphase Energy Growth:**
    For `k ≥ 2` pairwise disjoint `IsSubharmonicPhase`s `w₁, …, w_k` on `B(z₀, R)` and
    `0 < r₁ ≤ r₂ < R` with `I_{w_i}(z₀, r₁) > 0` for all `i`,
    `(r₂ / r₁)^(k²) ≤ ∏_{i=1}^k (I_{w_i}(z₀, r₂) / I_{w_i}(z₀, r₁))`. -/
theorem lemma_4_1_b_multiphase_growth {k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℂ → ℝ} {z₀ : ℂ}
    {R r₁ r₂ : ℝ}
    (hw : ∀ i, IsSubharmonicPhase (w i) z₀ R)
    (hdisj : ∀ i j, i ≠ j → ∀ z ∈ Metric.ball z₀ R, w i z * w j z = 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ < R)
    (hI_pos : ∀ i, 0 < dirichletEnergy (w i) z₀ r₁) :
    (r₂ / r₁) ^ (k ^ 2) ≤
      ∏ i : Fin k, (dirichletEnergy (w i) z₀ r₂ / dirichletEnergy (w i) z₀ r₁) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- First, for every `i`, since `I_{w_i}(r₁) > 0`, `w_i` is positive somewhere in `B(z₀, r₁)`!
  have hex_pos : ∀ i : Fin k, ∃ y ∈ Metric.ball z₀ r₁, 0 < w i y := by
    intro i
    by_contra hall
    push_neg at hall
    have hzero : dirichletEnergy (w i) z₀ r₁ = 0 := by
      unfold dirichletEnergy
      rw [intervalIntegral.integral_of_le hr₁.le, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ρ hρ => ?_)
      unfold circleEnergyDensity
      have hinner : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          phaseGradSq (w i) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = 0 := by
        rw [intervalIntegral.integral_of_le h2pi_pos.le]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun θ _ => ?_)
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ r₁ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hρ.2
        unfold phaseGradSq
        rw [if_neg (not_lt.mpr (hall _ hz))]
      rw [hinner, mul_zero]
    linarith [hI_pos i]
  -- Consequently, for every `i` and `r ∈ [r₁, r₂]`, `posAngleMeasure (w i) z₀ r > 0`!
  have hθ_pos : ∀ i : Fin k, ∀ r ∈ Set.Icc r₁ r₂, 0 < posAngleMeasure (w i) z₀ r := by
    intro i r hr
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hr₂R
    obtain ⟨y, hy, hypos⟩ := hex_pos i
    obtain ⟨θ₀, hθ₀_mem, hθ₀_pos⟩ := (hw i).max_principle_pos hr0 hrR ⟨y, Metric.ball_subset_ball hr.1 hy, hypos⟩
    -- Continuous `φ ↦ w i (z₀ + r e^{iφ})` is `> 0` at `θ₀ ∈ [0, 2π]`, hence `> 0` on a nonempty
    -- open subinterval `(a, b) ⊆ (0, 2π)`!
    have hcont : Continuous (fun φ : ℝ => w i (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) :=
      (hw i).continuousOn.comp_continuous (by fun_prop) (fun φ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := θ₀))
      (w i (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) / 2) (half_pos hθ₀_pos)
    set a : ℝ := max 0 (θ₀ - δ / 2)
    set b : ℝ := min (2 * Real.pi) (θ₀ + δ / 2)
    have hab : a < b := by
      dsimp [a, b]
      rcases eq_or_lt_of_le hθ₀_mem.1 with h0 | h0
      · rw [← h0]; simp only [zero_sub, zero_add]
        rw [max_eq_left (by linarith), lt_min_iff]
        exact ⟨h2pi_pos, half_pos hδ0⟩
      · rcases eq_or_lt_of_le hθ₀_mem.2 with h2p | h2p
        · rw [h2p]; rw [min_eq_left (by linarith), max_lt_iff]
          exact ⟨h2pi_pos, by linarith⟩
        · exact max_lt (lt_min h2pi_pos (by linarith)) (lt_min (by linarith) (by linarith))
    have hsub : Set.Ioo a b ⊆ {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
        0 < w i (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := by
      intro φ hφ
      refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) hφ.1, lt_of_lt_of_le hφ.2 (min_le_left _ _)⟩, ?_⟩
      have hd : dist φ θ₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : θ₀ - δ / 2 ≤ a := le_max_right _ _
        have h2 : b ≤ θ₀ + δ / 2 := min_le_right _ _
        exact ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      have h3 := hδ hd
      rw [Real.dist_eq] at h3
      linarith [(abs_lt.mp h3).1]
    have hfin : volume {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
        0 < w i (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono (fun _ h => h.1))
    unfold posAngleMeasure
    rw [Measure.real]
    have hle := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hle
    exact lt_of_lt_of_le (sub_pos.mpr hab) hle
  -- For all sufficiently small `ε > 0`, `dirichletEnergy (regPhase ε (w i)) z₀ r₁ > 0` for all `i`,
  -- so `lemma_4_1_multiphase_ode_growth` applies directly!
  have hlim₁ : ∀ i : Fin k,
      Tendsto (fun ε => dirichletEnergy (regPhase ε (w i)) z₀ r₁) (𝓝[>] (0 : ℝ))
        (𝓝 (dirichletEnergy (w i) z₀ r₁)) :=
    fun i => ((hw i).reg_tendsto_all hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)).2.2.2.1
  have hlim₂ : ∀ i : Fin k,
      Tendsto (fun ε => dirichletEnergy (regPhase ε (w i)) z₀ r₂) (𝓝[>] (0 : ℝ))
        (𝓝 (dirichletEnergy (w i) z₀ r₂)) :=
    fun i => ((hw i).reg_tendsto_all (lt_of_lt_of_le hr₁ hr₁₂) hr₂R).2.2.2.1
  have hlim_prod : Tendsto (fun ε =>
      ∏ i : Fin k, (dirichletEnergy (regPhase ε (w i)) z₀ r₂ /
                    dirichletEnergy (regPhase ε (w i)) z₀ r₁))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∏ i : Fin k, (dirichletEnergy (w i) z₀ r₂ / dirichletEnergy (w i) z₀ r₁))) :=
    tendsto_finset_prod Finset.univ (fun i _ => (hlim₂ i).div (hlim₁ i) (hI_pos i).ne')
  have hev_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin k, 0 < dirichletEnergy (regPhase ε (w i)) z₀ r₁ :=
    Filter.eventually_all.mpr (fun i => (hlim₁ i).eventually (Ioi_mem_nhds (hI_pos i)))
  refine ge_of_tendsto hlim_prod ?_
  filter_upwards [self_mem_nhdsWithin, hev_all] with ε hε hIε_pos
  refine lemma_4_1_multiphase_ode_growth k hk hr₁ hr₁₂
    (fun i r => dirichletEnergy (regPhase ε (w i)) z₀ r)
    (fun i r => circleEnergyDensity (regPhase ε (w i)) z₀ r)
    (fun i r => posAngleMeasure (w i) z₀ r) ?_ ?_ hθ_pos ?_ ?_
  · intro i r hr
    obtain ⟨hcd, hbounds, _, hlap⟩ := (hw i).reg_properties hε
    have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
    have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε (w i)) z₀ s) (Set.Icc r₁ r₂) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
      · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ hs.1) (lt_of_le_of_lt hs.2 hr₂R)).continuousAt.continuousWithinAt
      · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ (interior_subset hs).1)
          (lt_of_le_of_lt (interior_subset hs).2 hr₂R)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsm := interior_subset hs
        rw [(hcore.2.2.2 s (lt_of_lt_of_le hr₁ hsm.1) (lt_of_le_of_lt hsm.2 hr₂R)).deriv]
        unfold circleEnergyDensity
        exact mul_nonneg (hr₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
    exact lt_of_lt_of_le (hIε_pos i) (hmono ⟨le_rfl, hr₁₂⟩ hr hr.1)
  · intro i r hr
    obtain ⟨hcd, hbounds, _, hlap⟩ := (hw i).reg_properties hε
    exact (c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap).2.2.2 r
      (lt_of_lt_of_le hr₁ hr.1) (lt_of_le_of_lt hr.2 hr₂R)
  · intro r hr
    exact posAngleMeasure_sum_le hw hdisj (lt_of_lt_of_le hr₁ hr.1) (lt_of_le_of_lt hr.2 hr₂R)
  · intro i r hr
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hr₂R
    -- Pick any `j ≠ i` (exists since `2 ≤ k`) to get a zero of `w i` on `∂B(z₀, r)`!
    have hex_j : ∃ j : Fin k, j ≠ i := by
      by_cases hi0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congr_arg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congr_arg Fin.val h; dsimp at this; omega⟩
    obtain ⟨j, hji⟩ := hex_j
    obtain ⟨yj, hyj, hyj_pos⟩ := hex_pos j
    obtain ⟨θ₀, _, hθ₀_pos⟩ := (hw j).max_principle_pos hr0 hrR ⟨yj, Metric.ball_subset_ball hr.1 hyj, hyj_pos⟩
    have hz_ball : z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
    have hwi_zero : w i (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0 :=
      (mul_eq_zero.mp (hdisj i j hji.symm _ hz_ball)).resolve_right hθ₀_pos.ne'
    have hwirt := reg_circle_energy_flux_wirtinger (hw i) hr0 hrR (hθ_pos i r hr) hε ⟨θ₀, hwi_zero⟩ le_rfl
    obtain ⟨hcd, hbounds, _, hlap⟩ := (hw i).reg_properties hε
    have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
    have hIε_r : 0 < dirichletEnergy (regPhase ε (w i)) z₀ r := by
      have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε (w i)) z₀ s) (Set.Icc r₁ r₂) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
        · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ hs.1) (lt_of_le_of_lt hs.2 hr₂R)).continuousAt.continuousWithinAt
        · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ (interior_subset hs).1)
            (lt_of_le_of_lt (interior_subset hs).2 hr₂R)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsm := interior_subset hs
          rw [(hcore.2.2.2 s (lt_of_lt_of_le hr₁ hsm.1) (lt_of_le_of_lt hsm.2 hr₂R)).deriv]
          unfold circleEnergyDensity
          exact mul_nonneg (hr₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      exact lt_of_lt_of_le (hIε_pos i) (hmono ⟨le_rfl, hr₁₂⟩ hr hr.1)
    rw [div_le_div_iff₀ (hθ_pos i r hr) hIε_r]
    have h1 := mul_le_mul_of_nonneg_left hwirt h2pi_pos.le
    have h2 : 2 * Real.pi * (posAngleMeasure (w i) z₀ r * r / (2 * Real.pi) *
        circleEnergyDensity (regPhase ε (w i)) z₀ r) =
        r * circleEnergyDensity (regPhase ε (w i)) z₀ r * posAngleMeasure (w i) z₀ r := by
      field_simp [Real.pi_pos.ne']
    linarith

/-- **Lemma 4.1(b) — Two-Phase Energy-Saturation Gap Inequality (for Theorem 1.2 Step 2):**
    For two disjoint `IsSubharmonicPhase`s `w₁, w₂` on `B(z₀, R)` and `0 < s₁ ≤ s₂ < R` with
    `I_{w₁}(s₁) > 0`, `I_{w₂}(s₁) > 0`, and `2π - θ₁(r) ≥ δ > 0` on `[s₁, s₂]`, the nonnegative
    saturation integrand satisfies
    `∫_{s₁}^{s₂} (r e_{w₁}(r) / I_{w₁}(r) + 2π / (2π - θ₁(r)) - 4) / r dr ≤ log(J(s₂) / J(s₁))`,
    where `J(r) = I_{w₁}(r) I_{w₂}(r) / r⁴`. -/
theorem lemma_4_1_b_two_phase_entropy_gap {w₁ w₂ : ℂ → ℝ} {z₀ : ℂ} {R s₁ s₂ δ : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hdisj : ∀ z ∈ Metric.ball z₀ R, w₁ z * w₂ z = 0)
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂R : s₂ < R)
    (hI₁ : 0 < dirichletEnergy w₁ z₀ s₁) (hI₂ : 0 < dirichletEnergy w₂ z₀ s₁)
    (hδ : 0 < δ) (hgap : ∀ r ∈ Set.Icc s₁ s₂, δ ≤ 2 * Real.pi - posAngleMeasure w₁ z₀ r)
    (hθ₁_meas : Measurable (fun r => posAngleMeasure w₁ z₀ r)) :
    (∀ r ∈ Set.Icc s₁ s₂,
      0 ≤ (r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r +
           2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r) ∧
    (∫ r in s₁..s₂,
      (r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r +
       2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r) ≤
      Real.log ((dirichletEnergy w₁ z₀ s₂ * dirichletEnergy w₂ z₀ s₂ / s₂ ^ 4) /
                (dirichletEnergy w₁ z₀ s₁ * dirichletEnergy w₂ z₀ s₁ / s₁ ^ 4)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Helper: positive point in `B(z₀, s₁)` for each phase `w₁, w₂`:
  have hex_pos : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R → 0 < dirichletEnergy w z₀ s₁ →
      ∃ y ∈ Metric.ball z₀ s₁, 0 < w y := by
    intro w hw hIw
    by_contra hall; push_neg at hall
    have hzero : dirichletEnergy w z₀ s₁ = 0 := by
      unfold dirichletEnergy
      rw [intervalIntegral.integral_of_le hs₁.le, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ρ hρ => ?_)
      unfold circleEnergyDensity
      have hinner : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = 0 := by
        rw [intervalIntegral.integral_of_le h2pi_pos.le]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun θ _ => ?_)
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ s₁ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
        unfold phaseGradSq; rw [if_neg (not_lt.mpr (hall _ hz))]
      rw [hinner, mul_zero]
    linarith
  obtain ⟨y₁, hy₁, hy₁_pos⟩ := hex_pos w₁ hw₁ hI₁
  obtain ⟨y₂, hy₂, hy₂_pos⟩ := hex_pos w₂ hw₂ hI₂
  -- Helper: `0 < posAngleMeasure w₁ z₀ r` and `0 < posAngleMeasure w₂ z₀ r` on `[s₁, s₂]`:
  have hθ_pos_of : ∀ (w : ℂ → ℝ) (hw : IsSubharmonicPhase w z₀ R) (y : ℂ)
      (_ : y ∈ Metric.ball z₀ s₁) (_ : 0 < w y),
      ∀ r ∈ Set.Icc s₁ s₂, 0 < posAngleMeasure w z₀ r := by
    intro w hw y hy hypos r hr
    have hr0 : 0 < r := lt_of_lt_of_le hs₁ hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
    obtain ⟨θ₀, hθ₀_mem, hθ₀_pos⟩ := hw.max_principle_pos hr0 hrR ⟨y, Metric.ball_subset_ball hr.1 hy, hypos⟩
    have hcont : Continuous (fun φ : ℝ => w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) :=
      hw.continuousOn.comp_continuous (by fun_prop) (fun φ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR)
    obtain ⟨η, hη0, hη⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := θ₀))
      (w (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) / 2) (half_pos hθ₀_pos)
    set a : ℝ := max 0 (θ₀ - η / 2)
    set b : ℝ := min (2 * Real.pi) (θ₀ + η / 2)
    have hab : a < b := by
      dsimp [a, b]
      rcases eq_or_lt_of_le hθ₀_mem.1 with h0 | h0
      · rw [← h0]; simp only [zero_sub, zero_add]; rw [max_eq_left (by linarith), lt_min_iff]
        exact ⟨h2pi_pos, half_pos hη0⟩
      · rcases eq_or_lt_of_le hθ₀_mem.2 with h2p | h2p
        · rw [h2p]; rw [min_eq_left (by linarith), max_lt_iff]; exact ⟨h2pi_pos, by linarith⟩
        · exact max_lt (lt_min h2pi_pos (by linarith)) (lt_min (by linarith) (by linarith))
    have hsub : Set.Ioo a b ⊆ {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
        0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := by
      intro φ hφ
      refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) hφ.1, lt_of_lt_of_le hφ.2 (min_le_left _ _)⟩, ?_⟩
      have hd : dist φ θ₀ < η := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (θ₀ - η / 2), hφ.1],
               by linarith [min_le_right (2 * Real.pi) (θ₀ + η / 2), hφ.2]⟩
      have h3 := hη hd; rw [Real.dist_eq] at h3; linarith [(abs_lt.mp h3).1]
    have hfin : volume {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
        0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono (fun _ h => h.1))
    unfold posAngleMeasure
    rw [Measure.real]
    have hle := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hle
    exact lt_of_lt_of_le (sub_pos.mpr hab) hle
  have hθ₁_pos : ∀ r ∈ Set.Icc s₁ s₂, 0 < posAngleMeasure w₁ z₀ r := hθ_pos_of w₁ hw₁ y₁ hy₁ hy₁_pos
  have hθ₂_pos : ∀ r ∈ Set.Icc s₁ s₂, 0 < posAngleMeasure w₂ z₀ r := hθ_pos_of w₂ hw₂ y₂ hy₂ hy₂_pos
  have hsum_θ : ∀ r ∈ Set.Icc s₁ s₂, posAngleMeasure w₁ z₀ r + posAngleMeasure w₂ z₀ r ≤ 2 * Real.pi := by
    intro r hr
    let wf : Fin 2 → ℂ → ℝ := ![w₁, w₂]
    have hwf : ∀ i : Fin 2, IsSubharmonicPhase (wf i) z₀ R := fun i => by fin_cases i <;> assumption
    have hdj : ∀ i j : Fin 2, i ≠ j → ∀ z ∈ Metric.ball z₀ R, wf i z * wf j z = 0 := by
      intro i j hij z hz
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj z hz
      · rw [mul_comm]; exact hdisj z hz
      · exact absurd rfl hij
    have hle := posAngleMeasure_sum_le hwf hdj (lt_of_lt_of_le hs₁ hr.1) (lt_of_le_of_lt hr.2 hs₂R)
    simpa [Fin.sum_univ_two, wf] using hle
  -- Part 1: Pointwise nonnegativity of the integrand on `[s₁, s₂]`:
  have hpt_nn : ∀ r ∈ Set.Icc s₁ s₂,
      0 ≤ (r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r +
           2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hs₁ hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
    obtain ⟨θ₀, _, hθ₀_pos⟩ := hw₂.max_principle_pos hr0 hrR ⟨y₂, Metric.ball_subset_ball hr.1 hy₂, hy₂_pos⟩
    have hz_ball : z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
    have hw₁_0 : w₁ (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0 :=
      (mul_eq_zero.mp (hdisj _ hz_ball)).resolve_right hθ₀_pos.ne'
    have hwirt := circle_energy_flux_wirtinger hw₁ hr0 hrR (hθ₁_pos r hr) ⟨θ₀, hw₁_0⟩ le_rfl
    have hI₁_r : 0 < dirichletEnergy w₁ z₀ r := lt_of_lt_of_le hI₁ (hw₁.dirichletEnergy_mono hs₁ hr.1 hrR)
    have hge1 : 2 * Real.pi / posAngleMeasure w₁ z₀ r ≤
        r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r := by
      rw [div_le_div_iff₀ (hθ₁_pos r hr) hI₁_r]
      have h1 := mul_le_mul_of_nonneg_left hwirt h2pi_pos.le
      have h2 : 2 * Real.pi * (posAngleMeasure w₁ z₀ r * r / (2 * Real.pi) * circleEnergyDensity w₁ z₀ r) =
          r * circleEnergyDensity w₁ z₀ r * posAngleMeasure w₁ z₀ r := by
        field_simp [Real.pi_pos.ne']
      linarith
    have hcs := lemma_4_1_cauchy_schwarz_angles 2 le_rfl ![posAngleMeasure w₁ z₀ r, 2 * Real.pi - posAngleMeasure w₁ z₀ r]
      (fun i => by fin_cases i; exact hθ₁_pos r hr; exact lt_of_lt_of_le hδ (hgap r hr))
      (by simp [Fin.sum_univ_two])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at hcs
    have hnum : 0 ≤ r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r +
        2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4 := by linarith
    exact div_nonneg hnum hr0.le
  -- Part 2: Prove the integral bound for `regPhase ε w₁, regPhase ε w₂` via FTC, then pass `ε ↓ 0`!
  have hlim₁_s1 := (hw₁.reg_tendsto_all hs₁ (lt_of_le_of_lt hs₁₂ hs₂R)).2.2.2.1
  have hlim₁_s2 := (hw₁.reg_tendsto_all (lt_of_lt_of_le hs₁ hs₁₂) hs₂R).2.2.2.1
  have hlim₂_s1 := (hw₂.reg_tendsto_all hs₁ (lt_of_le_of_lt hs₁₂ hs₂R)).2.2.2.1
  have hlim₂_s2 := (hw₂.reg_tendsto_all (lt_of_lt_of_le hs₁ hs₁₂) hs₂R).2.2.2.1
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dirichletEnergy w₁ z₀ s₁ / 2 < dirichletEnergy (regPhase ε w₁) z₀ s₁ ∧
      0 < dirichletEnergy (regPhase ε w₂) z₀ s₁ :=
    (hlim₁_s1.eventually (Ioi_mem_nhds (half_lt_self hI₁))).and (hlim₂_s1.eventually (Ioi_mem_nhds hI₂))
  have hreg_bound : ∀ ε, 0 < ε →
      dirichletEnergy w₁ z₀ s₁ / 2 < dirichletEnergy (regPhase ε w₁) z₀ s₁ →
      0 < dirichletEnergy (regPhase ε w₂) z₀ s₁ →
      (∫ r in s₁..s₂,
        (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
         2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r) ≤
      Real.log ((dirichletEnergy (regPhase ε w₁) z₀ s₂ * dirichletEnergy (regPhase ε w₂) z₀ s₂ / s₂ ^ 4) /
                (dirichletEnergy (regPhase ε w₁) z₀ s₁ * dirichletEnergy (regPhase ε w₂) z₀ s₁ / s₁ ^ 4)) := by
    intro ε hε hI₁ε hI₂ε
    obtain ⟨hcd₁, hbounds₁, _, hlap₁⟩ := hw₁.reg_properties hε
    obtain ⟨hcd₂, hbounds₂, _, hlap₂⟩ := hw₂.reg_properties hε
    have hcore₁ := c2_subharmonic_core_bounds hcd₁ (fun z hz => (hbounds₁ z hz).1) hlap₁
    have hcore₂ := c2_subharmonic_core_bounds hcd₂ (fun z hz => (hbounds₂ z hz).1) hlap₂
    have hI₁ε_pos : ∀ r ∈ Set.Icc s₁ s₂, 0 < dirichletEnergy (regPhase ε w₁) z₀ r := by
      intro r hr
      have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε w₁) z₀ s) (Set.Icc s₁ s₂) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
        · exact fun s hs => (hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ hs.1) (lt_of_le_of_lt hs.2 hs₂R)).continuousAt.continuousWithinAt
        · exact fun s hs => (hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ (interior_subset hs).1)
            (lt_of_le_of_lt (interior_subset hs).2 hs₂R)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsm := interior_subset hs
          rw [(hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ hsm.1) (lt_of_le_of_lt hsm.2 hs₂R)).deriv]
          unfold circleEnergyDensity
          exact mul_nonneg (hs₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      exact lt_of_lt_of_le (lt_trans (half_pos hI₁) hI₁ε) (hmono ⟨le_rfl, hs₁₂⟩ hr hr.1)
    have hI₂ε_pos : ∀ r ∈ Set.Icc s₁ s₂, 0 < dirichletEnergy (regPhase ε w₂) z₀ r := by
      intro r hr
      have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε w₂) z₀ s) (Set.Icc s₁ s₂) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
        · exact fun s hs => (hcore₂.2.2.2 s (lt_of_lt_of_le hs₁ hs.1) (lt_of_le_of_lt hs.2 hs₂R)).continuousAt.continuousWithinAt
        · exact fun s hs => (hcore₂.2.2.2 s (lt_of_lt_of_le hs₁ (interior_subset hs).1)
            (lt_of_le_of_lt (interior_subset hs).2 hs₂R)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsm := interior_subset hs
          rw [(hcore₂.2.2.2 s (lt_of_lt_of_le hs₁ hsm.1) (lt_of_le_of_lt hsm.2 hs₂R)).deriv]
          unfold circleEnergyDensity
          exact mul_nonneg (hs₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      exact lt_of_lt_of_le hI₂ε (hmono ⟨le_rfl, hs₁₂⟩ hr hr.1)
    -- Antiderivative `G(r) = log(I₁_ε(r)) + log(I₂_ε(r)) - 4 log r`:
    let G : ℝ → ℝ := fun r =>
      Real.log (dirichletEnergy (regPhase ε w₁) z₀ r) +
      Real.log (dirichletEnergy (regPhase ε w₂) z₀ r) - 4 * Real.log r
    let G' : ℝ → ℝ := fun r =>
      circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
      circleEnergyDensity (regPhase ε w₂) z₀ r / dirichletEnergy (regPhase ε w₂) z₀ r - 4 / r
    have hG_d : ∀ r ∈ Set.uIcc s₁ s₂, HasDerivAt G (G' r) r := by
      intro r hr
      rw [Set.uIcc_of_le hs₁₂] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hs₁ hr.1
      have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
      have h1 := (hcore₁.2.2.2 r hr0 hrR).log (hI₁ε_pos r hr).ne'
      have h2 := (hcore₂.2.2.2 r hr0 hrR).log (hI₂ε_pos r hr).ne'
      have h3 := (Real.hasDerivAt_log hr0.ne').const_mul 4
      refine ((h1.add h2).sub h3).congr_deriv ?_
      dsimp [G']; ring
    have hint_ratio : ∀ (w : ℂ → ℝ) (hw : IsSubharmonicPhase w z₀ R)
        (hIpos : ∀ r ∈ Set.Icc s₁ s₂, 0 < dirichletEnergy (regPhase ε w) z₀ r),
        IntervalIntegrable (fun r => circleEnergyDensity (regPhase ε w) z₀ r /
          dirichletEnergy (regPhase ε w) z₀ r) volume s₁ s₂ := by
      intro w hw hIpos
      obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
      have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
        (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc s₁ s₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hs₁.le.trans h1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt h2 hs₂R
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          p.1 * gradSqReal (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
          ((volume.restrict (Set.Ioc s₁ s₂)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact ((continuous_fst.continuousOn.mul (hgs_c.comp (by fun_prop) hmaps)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hint_ced : IntegrableOn (circleEnergyDensity (regPhase ε w) z₀) (Set.Ioc s₁ s₂) volume := by
        refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ hρ => ?_) measurableSet_Ioc
        unfold circleEnergyDensity
        rw [intervalIntegral.integral_of_le h2pi_pos.le, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
        congr 1
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hs₁.le.trans hρ.1.le), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_le_of_lt hρ.2 hs₂R
        unfold phaseGradSq; split_ifs with hpos
        · rfl
        · have hv0 : regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
            le_antisymm (not_lt.mp hpos) (hbounds _ hz).1
          have hmin : IsLocalMin (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            rw [hv0]; exact (hbounds u hu).1
          symm; simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      have hinv_c : ContinuousOn (fun r => (dirichletEnergy (regPhase ε w) z₀ r)⁻¹) (Set.Icc s₁ s₂) :=
        ContinuousOn.inv₀
          (fun r hr => (hcore.2.2.2 r (lt_of_lt_of_le hs₁ hr.1) (lt_of_le_of_lt hr.2 hs₂R)).continuousAt.continuousWithinAt)
          (fun r hr => (hIpos r hr).ne')
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_c
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs₁₂]
      refine Integrable.mono' (hint_ced.const_mul (max M 0))
        ((hint_ced.aestronglyMeasurable.mul
          ((hinv_c.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).congr
          (Filter.Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hced_nn : 0 ≤ circleEnergyDensity (regPhase ε w) z₀ r :=
        mul_nonneg (hs₁.le.trans hr.1.le) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      have hinv_le : (dirichletEnergy (regPhase ε w) z₀ r)⁻¹ ≤ max M 0 := by
        have h1 := hM r (Set.Ioc_subset_Icc_self hr)
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hIpos r (Set.Ioc_subset_Icc_self hr)).le)] at h1
        exact h1.trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hced_nn (hIpos r (Set.Ioc_subset_Icc_self hr)).le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hinv_le hced_nn
    have hint_4 : IntervalIntegrable (fun r : ℝ => 4 / r) volume s₁ s₂ :=
      (continuousOn_const.div continuousOn_id (fun r hr => (lt_of_lt_of_le hs₁ hr.1).ne')).intervalIntegrable_of_Icc hs₁₂
    have hint_G' : IntervalIntegrable G' volume s₁ s₂ :=
      ((hint_ratio w₁ hw₁ hI₁ε_pos).add (hint_ratio w₂ hw₂ hI₂ε_pos)).sub hint_4
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d hint_G'
    -- `hint_lhs` is integrable on `[s₁, s₂]` since `2π / (2π - θ₁(r)) ≤ 2π / δ`:
    have hint_θ_term : IntervalIntegrable (fun r => (2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r)
        volume s₁ s₂ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs₁₂]
      have hm : Measurable (fun r => (2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r) :=
        ((measurable_const.div (measurable_const.sub hθ₁_meas)).sub measurable_const).div measurable_id
      refine Integrable.mono'
        (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (2 * Real.pi / δ + 4) / s₁) (Set.Ioc s₁ s₂) volume)
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_mem : r ∈ Set.Icc s₁ s₂ := Set.Ioc_subset_Icc_self hr
      have hdiv_le : 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) ≤ 2 * Real.pi / δ :=
        div_le_div_of_nonneg_left h2pi_pos.le hδ (hgap r hr_mem)
      have hdiv_nn : 0 ≤ 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) :=
        div_nonneg h2pi_pos.le (lt_of_lt_of_le hδ (hgap r hr_mem)).le
      have habs : |2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4| ≤ 2 * Real.pi / δ + 4 := by
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans hs₁ hr.1)]
      exact (div_le_div_of_nonneg_right habs (lt_trans hs₁ hr.1).le).trans
        (div_le_div_of_nonneg_left (by positivity) hs₁ hr.1.le)
    have hint_lhs : IntervalIntegrable (fun r =>
        (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
         2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r) volume s₁ s₂ := by
      have hcongr : ∀ r ∈ Set.Icc s₁ s₂,
          (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
           2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r =
          circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
          (2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r := fun r hr => by
        have hr0 : r ≠ 0 := (lt_of_lt_of_le hs₁ hr.1).ne'
        field_simp [hr0]; ring
      exact ((hint_ratio w₁ hw₁ hI₁ε_pos).add hint_θ_term).congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        rw [Set.uIoc_of_le hs₁₂] at hr
        exact (hcongr r (Set.Ioc_subset_Icc_self hr)).symm)
    have hpt_le : ∀ r ∈ Set.Icc s₁ s₂,
        (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
         2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r ≤ G' r := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hs₁ hr.1
      have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
      obtain ⟨θ₀, _, hθ₀_pos⟩ := hw₁.max_principle_pos hr0 hrR ⟨y₁, Metric.ball_subset_ball hr.1 hy₁, hy₁_pos⟩
      have hz_ball : z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
      have hw₂_0 : w₂ (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0 :=
        (mul_eq_zero.mp (hdisj _ hz_ball)).resolve_left hθ₀_pos.ne'
      have hθ₂_le : posAngleMeasure w₂ z₀ r ≤ 2 * Real.pi - posAngleMeasure w₁ z₀ r := by
        linarith [hsum_θ r hr]
      have hwirt₂ := reg_circle_energy_flux_wirtinger hw₂ hr0 hrR (lt_of_lt_of_le hδ (hgap r hr)) hε
        ⟨θ₀, hw₂_0⟩ hθ₂_le
      have hge2 : 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) ≤
          r * circleEnergyDensity (regPhase ε w₂) z₀ r / dirichletEnergy (regPhase ε w₂) z₀ r := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le hδ (hgap r hr)) (hI₂ε_pos r hr)]
        have h1 := mul_le_mul_of_nonneg_left hwirt₂ h2pi_pos.le
        have h2 : 2 * Real.pi * ((2 * Real.pi - posAngleMeasure w₁ z₀ r) * r / (2 * Real.pi) *
            circleEnergyDensity (regPhase ε w₂) z₀ r) =
            r * circleEnergyDensity (regPhase ε w₂) z₀ r * (2 * Real.pi - posAngleMeasure w₁ z₀ r) := by
          field_simp [Real.pi_pos.ne']
        linarith
      have hrew : G' r = (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
          r * circleEnergyDensity (regPhase ε w₂) z₀ r / dirichletEnergy (regPhase ε w₂) z₀ r - 4) / r := by
        dsimp [G']; field_simp [hr0.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) hr0.le
    have hmono := intervalIntegral.integral_mono_on hs₁₂ hint_lhs hint_G' hpt_le
    rw [hftc] at hmono
    -- Identify `G s₂ - G s₁ = log(J_ε(s₂) / J_ε(s₁))`:
    have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂
    have hG_eq : G s₂ - G s₁ =
        Real.log ((dirichletEnergy (regPhase ε w₁) z₀ s₂ * dirichletEnergy (regPhase ε w₂) z₀ s₂ / s₂ ^ 4) /
                  (dirichletEnergy (regPhase ε w₁) z₀ s₁ * dirichletEnergy (regPhase ε w₂) z₀ s₁ / s₁ ^ 4)) := by
      have h1a := (hI₁ε_pos s₁ ⟨le_rfl, hs₁₂⟩).ne'
      have h1b := (hI₁ε_pos s₂ ⟨hs₁₂, le_rfl⟩).ne'
      have h2a := (hI₂ε_pos s₁ ⟨le_rfl, hs₁₂⟩).ne'
      have h2b := (hI₂ε_pos s₂ ⟨hs₁₂, le_rfl⟩).ne'
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul h1b h2b, Real.log_mul h1a h2a,
        Real.log_pow, Real.log_pow]
      dsimp [G]
    rwa [hG_eq] at hmono
  -- Pass `ε ↓ 0` via DCT on `[s₁, s₂]`!
  obtain ⟨L₁, hL₁0, hL₁⟩ := hw₁.grad_bounded s₂ (lt_of_lt_of_le hs₁ hs₁₂) hs₂R
  set B : ℝ := (2 * Real.pi * s₂ ^ 2 * L₁ ^ 2 / (dirichletEnergy w₁ z₀ s₁ / 2) + 2 * Real.pi / δ + 4) / s₁
  have hlim_lhs : Tendsto (fun ε => ∫ r in s₁..s₂,
      (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
       2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ r in s₁..s₂,
        (r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r +
         2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r)) := by
    refine intervalIntegral_tendsto_of_dominated hs₁₂ (B := B) (by positivity) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hev_pos] with ε hε ⟨hI₁ε, _⟩
      obtain ⟨hcd₁, hbounds₁, _, hlap₁⟩ := hw₁.reg_properties hε
      have hcore₁ := c2_subharmonic_core_bounds hcd₁ (fun z hz => (hbounds₁ z hz).1) hlap₁
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w₁)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd₁.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hgs_c : ContinuousOn (gradSqReal (regPhase ε w₁)) (Metric.ball z₀ R) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
        (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc s₁ s₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hs₁.le.trans h1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt h2 hs₂R
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          p.1 * gradSqReal (regPhase ε w₁) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
          ((volume.restrict (Set.Ioc s₁ s₂)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact ((continuous_fst.continuousOn.mul (hgs_c.comp (by fun_prop) hmaps)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hm_ced : AEStronglyMeasurable (circleEnergyDensity (regPhase ε w₁) z₀) (volume.restrict (Set.Ioc s₁ s₂)) := by
        refine hint_p.integral_prod_left.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
        unfold circleEnergyDensity
        rw [intervalIntegral.integral_of_le h2pi_pos.le, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
        congr 1
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hs₁.le.trans hρ.1.le), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_le_of_lt hρ.2 hs₂R
        unfold phaseGradSq; split_ifs with hpos
        · rfl
        · have hv0 : regPhase ε w₁ (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
            le_antisymm (not_lt.mp hpos) (hbounds₁ _ hz).1
          have hmin : IsLocalMin (regPhase ε w₁) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            rw [hv0]; exact (hbounds₁ u hu).1
          symm; simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      have hde_c : ContinuousOn (fun r => dirichletEnergy (regPhase ε w₁) z₀ r) (Set.Icc s₁ s₂) :=
        fun r hr => (hcore₁.2.2.2 r (lt_of_lt_of_le hs₁ hr.1) (lt_of_le_of_lt hr.2 hs₂R)).continuousAt.continuousWithinAt
      have hI₁ε_all : ∀ r ∈ Set.Icc s₁ s₂, 0 < dirichletEnergy (regPhase ε w₁) z₀ r := by
        intro r hr
        have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε w₁) z₀ s) (Set.Icc s₁ s₂) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
          · exact hde_c
          · exact fun s hs => (hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ (interior_subset hs).1)
              (lt_of_le_of_lt (interior_subset hs).2 hs₂R)).differentiableAt.differentiableWithinAt
          · intro s hs
            have hsm := interior_subset hs
            rw [(hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ hsm.1) (lt_of_le_of_lt hsm.2 hs₂R)).deriv]
            unfold circleEnergyDensity
            exact mul_nonneg (hs₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
        exact lt_of_lt_of_le (lt_trans (half_pos hI₁) hI₁ε) (hmono ⟨le_rfl, hs₁₂⟩ hr hr.1)
      have hm_de_inv : AEStronglyMeasurable (fun r => (dirichletEnergy (regPhase ε w₁) z₀ r)⁻¹) (volume.restrict (Set.Ioc s₁ s₂)) :=
        ((hde_c.inv₀ (fun r hr => (hI₁ε_all r hr).ne')).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hm_θ : AEStronglyMeasurable (fun r => 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r))
          (volume.restrict (Set.Ioc s₁ s₂)) :=
        (measurable_const.div (measurable_const.sub hθ₁_meas)).aestronglyMeasurable
      have hm_num : AEStronglyMeasurable (fun r =>
          r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
          2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) (volume.restrict (Set.Ioc s₁ s₂)) :=
        ((((measurable_id.aestronglyMeasurable.mul hm_ced).mul hm_de_inv).congr
          (Filter.Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm)).add hm_θ).sub aestronglyMeasurable_const
      have hm_inv_r : AEStronglyMeasurable (fun r : ℝ => r⁻¹) (volume.restrict (Set.Ioc s₁ s₂)) :=
        (continuousOn_id.inv₀ (fun r hr => (lt_trans hs₁ hr.1).ne')).aestronglyMeasurable measurableSet_Ioc
      exact (hm_num.mul hm_inv_r).congr
        (Filter.Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm)
    · filter_upwards [self_mem_nhdsWithin, hev_pos] with ε hε ⟨hI₁ε, _⟩ r hr
      obtain ⟨hcd₁, hbounds₁, hgrad₁, hlap₁⟩ := hw₁.reg_properties hε
      have hcore₁ := c2_subharmonic_core_bounds hcd₁ (fun z hz => (hbounds₁ z hz).1) hlap₁
      have hr0 : 0 < r := lt_trans hs₁ hr.1
      have hr_mem : r ∈ Set.Icc s₁ s₂ := Set.Ioc_subset_Icc_self hr
      -- `I₁_ε(r) ≥ I₁_ε(s₁) > I₁(s₁) / 2` and `circleEnergyDensity ≤ 2π s₂ L₁²`!
      have hI₁ε_r : dirichletEnergy w₁ z₀ s₁ / 2 < dirichletEnergy (regPhase ε w₁) z₀ r := by
        have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε w₁) z₀ s) (Set.Icc s₁ s₂) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
          · exact fun s hs => (hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ hs.1) (lt_of_le_of_lt hs.2 hs₂R)).continuousAt.continuousWithinAt
          · exact fun s hs => (hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ (interior_subset hs).1)
              (lt_of_le_of_lt (interior_subset hs).2 hs₂R)).differentiableAt.differentiableWithinAt
          · intro s hs
            have hsm := interior_subset hs
            rw [(hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ hsm.1) (lt_of_le_of_lt hsm.2 hs₂R)).deriv]
            unfold circleEnergyDensity
            exact mul_nonneg (hs₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
        exact lt_of_lt_of_le hI₁ε (hmono ⟨le_rfl, hs₁₂⟩ hr_mem hr.1.le)
      have hced_le : circleEnergyDensity (regPhase ε w₁) z₀ r ≤ 2 * Real.pi * s₂ * L₁ ^ 2 := by
        unfold circleEnergyDensity
        have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w₁)) (Metric.ball z₀ R) := fun z hz =>
          ((hcd₁.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
        have hgs_c : ContinuousOn (gradSqReal (regPhase ε w₁)) (Metric.ball z₀ R) :=
          (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
          (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
        have hmaps_r : MapsTo (fun θ : ℝ => z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_le_of_lt hr.2 hs₂R
        have hc_r : ContinuousOn (fun θ : ℝ => phaseGradSq (regPhase ε w₁) (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
          refine (hgs_c.comp (by fun_prop) hmaps_r).congr (fun θ hθ => ?_)
          have hz := hmaps_r hθ
          set z : ℂ := z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase ε w₁ z = 0 := le_antisymm (not_lt.mp hpos) (hbounds₁ z hz).1
            have hmin : IsLocalMin (regPhase ε w₁) z := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds₁ u hu).1
            change (0 : ℝ) = gradSqReal (regPhase ε w₁) z
            simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
        have hpt_θ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            phaseGradSq (regPhase ε w₁) (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ L₁ ^ 2 := by
          intro θ hθ
          have hz := hmaps_r hθ
          set z : ℂ := z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hz_c : z ∈ Metric.closedBall z₀ s₂ := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
          have h1 : phaseGradSq (regPhase ε w₁) z ≤ gradSqReal (regPhase ε w₁) z := by
            unfold phaseGradSq; split_ifs; exact le_rfl; exact gradSqReal_nonneg _ _
          rw [hgrad₁ z hz] at h1
          have hψ' := smoothPosApproxDeriv_bounds hε (w₁ z)
          have hsq1 : smoothPosApproxDeriv ε (w₁ z) ^ 2 ≤ 1 := by nlinarith [hψ'.1, hψ'.2]
          have hpg : phaseGradSq w₁ z ≤ L₁ ^ 2 := by
            unfold phaseGradSq; split_ifs with hpos; exact hL₁ z hz_c hpos; exact sq_nonneg L₁
          exact h1.trans ((mul_le_of_le_one_left (phaseGradSq_nonneg _ _) hsq1).trans hpg)
        have hm := intervalIntegral.integral_mono_on h2pi_pos.le (hc_r.intervalIntegrable_of_Icc h2pi_pos.le)
          (intervalIntegrable_const (μ := volume)) hpt_θ
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
        have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            phaseGradSq (regPhase ε w₁) (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _)
        have hmul := mul_le_mul hr.2 hm hnn (lt_of_lt_of_le hs₁ hs₁₂).le
        linarith
      have hced_nn : 0 ≤ circleEnergyDensity (regPhase ε w₁) z₀ r :=
        mul_nonneg hr0.le (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      have hterm1 : r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r ≤
          2 * Real.pi * s₂ ^ 2 * L₁ ^ 2 / (dirichletEnergy w₁ z₀ s₁ / 2) := by
        have hnum : r * circleEnergyDensity (regPhase ε w₁) z₀ r ≤ 2 * Real.pi * s₂ ^ 2 * L₁ ^ 2 := by
          have h1 := mul_le_mul hr.2 hced_le hced_nn (lt_of_lt_of_le hs₁ hs₁₂).le
          linarith
        exact (div_le_div_of_nonneg_right hnum (lt_trans (half_pos hI₁) hI₁ε_r).le).trans
          (div_le_div_of_nonneg_left (by positivity) (half_pos hI₁) hI₁ε_r.le)
      have hterm1_nn : 0 ≤ r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r :=
        div_nonneg (mul_nonneg hr0.le hced_nn) (lt_trans (half_pos hI₁) hI₁ε_r).le
      have hterm2 : 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) ≤ 2 * Real.pi / δ :=
        div_le_div_of_nonneg_left h2pi_pos.le hδ (hgap r hr_mem)
      have hterm2_nn : 0 ≤ 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) :=
        div_nonneg h2pi_pos.le (lt_of_lt_of_le hδ (hgap r hr_mem)).le
      have habs : |r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
          2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4| ≤
          2 * Real.pi * s₂ ^ 2 * L₁ ^ 2 / (dirichletEnergy w₁ z₀ s₁ / 2) + 2 * Real.pi / δ + 4 := by
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hr0]
      exact (div_le_div_of_nonneg_right habs hr0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hs₁ hr.1.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 < r := lt_trans hs₁ hr.1
      have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
      have hI₁_r : 0 < dirichletEnergy w₁ z₀ r := lt_of_lt_of_le hI₁ (hw₁.dirichletEnergy_mono hs₁ hr.1.le hrR)
      have h1 := (((tendsto_const_nhds (x := r)).mul (hw₁.reg_tendsto_all hr0 hrR).2.2.1).div
        (hw₁.reg_tendsto_all hr0 hrR).2.2.2.1 hI₁_r.ne')
      exact ((h1.add tendsto_const_nhds).sub tendsto_const_nhds).div_const r
  have hlim_rhs : Tendsto (fun ε =>
      Real.log ((dirichletEnergy (regPhase ε w₁) z₀ s₂ * dirichletEnergy (regPhase ε w₂) z₀ s₂ / s₂ ^ 4) /
                (dirichletEnergy (regPhase ε w₁) z₀ s₁ * dirichletEnergy (regPhase ε w₂) z₀ s₁ / s₁ ^ 4)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log ((dirichletEnergy w₁ z₀ s₂ * dirichletEnergy w₂ z₀ s₂ / s₂ ^ 4) /
                    (dirichletEnergy w₁ z₀ s₁ * dirichletEnergy w₂ z₀ s₁ / s₁ ^ 4)))) := by
    have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂
    have hI₁_s2 : 0 < dirichletEnergy w₁ z₀ s₂ := lt_of_lt_of_le hI₁ (hw₁.dirichletEnergy_mono hs₁ hs₁₂ hs₂R)
    have hI₂_s2 : 0 < dirichletEnergy w₂ z₀ s₂ := lt_of_lt_of_le hI₂ (hw₂.dirichletEnergy_mono hs₁ hs₁₂ hs₂R)
    have hnum := ((hlim₁_s2.mul hlim₂_s2).div_const (s₂ ^ 4))
    have hden := ((hlim₁_s1.mul hlim₂_s1).div_const (s₁ ^ 4))
    have hq := hnum.div hden (by positivity)
    exact (Real.continuousAt_log (by positivity)).tendsto.comp hq
  refine ⟨hpt_nn, le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev_pos] with ε hε ⟨hI₁ε, hI₂ε⟩
  exact hreg_bound ε hε hI₁ε hI₂ε

/-! ### Part 6: Small-Radius Linear Asymptotic & Lemma 4.1(c) (ACF Monotonicity & Mean-Square Bound) -/

/-- Auxiliary angle integral: for any `α : ℝ`,
    `∫₀^{2π} (if 0 < cos (θ - α) then 1 else 0) dθ = π`. -/
lemma integral_cos_pos_indicator (α : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), if 0 < Real.cos (θ - α) then (1 : ℝ) else 0) = Real.pi := by
  let g : ℝ → ℝ := fun θ => if 0 < Real.cos (θ - α) then 1 else 0
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ => by
    dsimp [g]
    have : θ + 2 * Real.pi - α = (θ - α) + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi]
  have hshift := hg_per.intervalIntegral_add_eq 0 (α - Real.pi / 2)
  rw [zero_add] at hshift
  rw [hshift]
  have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ => if 0 < Real.cos u then (1 : ℝ) else 0) α
    (a := α - Real.pi / 2) (b := α - Real.pi / 2 + 2 * Real.pi)
  have heq1 : α - Real.pi / 2 - α = -Real.pi / 2 := by ring
  have heq2 : α - Real.pi / 2 + 2 * Real.pi - α = 3 * Real.pi / 2 := by ring
  rw [heq1, heq2] at hcomp
  change (∫ θ in (α - Real.pi / 2)..(α - Real.pi / 2 + 2 * Real.pi),
    (fun u => if 0 < Real.cos u then (1 : ℝ) else 0) (θ - α)) = Real.pi
  rw [hcomp]
  -- Split `[-π/2, 3π/2]` at `π/2`!
  have h1 : (∫ u in (-Real.pi / 2)..(Real.pi / 2), if 0 < Real.cos u then (1 : ℝ) else 0) = Real.pi := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hcongr : ∫ u in Set.Ioo (-Real.pi / 2) (Real.pi / 2), (if 0 < Real.cos u then (1 : ℝ) else 0) =
        ∫ u in Set.Ioo (-Real.pi / 2) (Real.pi / 2), (1 : ℝ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
      rw [if_pos (Real.cos_pos_of_mem_Ioo (by rw [← neg_div]; exact hu))]
    rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have h2 : (∫ u in (Real.pi / 2)..(3 * Real.pi / 2), if 0 < Real.cos u then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun u hu => ?_)
    have hneg : Real.cos u < 0 := by
      have hmem : u - Real.pi ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hpos := Real.cos_pos_of_mem_Ioo (by rw [← neg_div]; exact hmem)
      have hcos : Real.cos (u - Real.pi) = -Real.cos u := Real.cos_sub_pi u
      linarith
    rw [if_neg (not_lt.mpr hneg.le)]
  have hi1 : IntervalIntegrable (fun u : ℝ => if 0 < Real.cos u then (1 : ℝ) else 0) volume
      (-Real.pi / 2) (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    refine (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) volume).congr_fun
      (fun u hu => (if_pos (Real.cos_pos_of_mem_Ioo (by rw [← neg_div]; exact hu))).symm) measurableSet_Ioo
  have hi2 : IntervalIntegrable (fun u : ℝ => if 0 < Real.cos u then (1 : ℝ) else 0) volume
      (Real.pi / 2) (3 * Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) volume).congr_fun
      (fun u hu => ?_) measurableSet_Ioo
    have hmem : u - Real.pi ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hneg : Real.cos u < 0 := by linarith [Real.cos_pos_of_mem_Ioo (by rw [← neg_div]; exact hmem), Real.cos_sub_pi u]
    exact (if_neg (not_lt.mpr hneg.le)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2, add_zero]

/-- **Small-Radius Quadratic Limit for Locally `C¹` Half-Space Phases:**
    If `IsSubharmonicPhase w z₀ R` agrees with `max (h z) 0` on a small ball `B(z₀, δ₀)`
    (`0 < δ₀ ≤ R`), where `h` is `C¹` on `B(z₀, δ₀)` with `h z₀ = 0` and `|∇h(z₀)|² > 0`, then
    `I_w(z₀, r) / r² → (π / 2) * |∇h(z₀)|²` as `r ↓ 0`. -/
theorem dirichletEnergy_div_sq_tendsto_of_c1_pos {w h : ℂ → ℝ} {z₀ : ℂ} {R δ₀ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hδ₀ : 0 < δ₀) (hδR : δ₀ ≤ R)
    (hh_cd : ContDiffOn ℝ 1 h (Metric.ball z₀ δ₀))
    (hh0 : h z₀ = 0) (hg_pos : 0 < gradSqReal h z₀)
    (hlocal : ∀ z ∈ Metric.ball z₀ δ₀, w z = max (h z) 0) :
    Tendsto (fun r => dirichletEnergy w z₀ r / r ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi / 2) * gradSqReal h z₀)) := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- Gradient vector `g = (hx(z₀), hy(z₀)) ≠ 0`, `‖g‖² = gradSqReal h z₀ > 0`, angle `α = arg g`:
  set g : ℂ := ⟨partialX h z₀, partialY h z₀⟩
  have hg_norm_sq : ‖g‖ ^ 2 = gradSqReal h z₀ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, gradSqReal]; dsimp [g]; ring
  have hg_norm_pos : 0 < ‖g‖ := by nlinarith [norm_nonneg g]
  set α : ℝ := Complex.arg g
  have hdir_eq : ∀ θ : ℝ, Real.cos θ * partialX h z₀ + Real.sin θ * partialY h z₀ =
      ‖g‖ * Real.cos (θ - α) := by
    intro θ
    have hpol := Complex.norm_mul_exp_arg_mul_I g
    have hre : partialX h z₀ = ‖g‖ * Real.cos α := by
      have := congr_arg Complex.re hpol
      simpa [g, α, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this.symm
    have him : partialY h z₀ = ‖g‖ * Real.sin α := by
      have := congr_arg Complex.im hpol
      simpa [g, α, Complex.exp_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using this.symm
    rw [hre, him, Real.cos_sub]; ring
  -- Continuity of `gradSqReal h` on `B(z₀, δ₀)`:
  have hfd_c : ContinuousOn (fderiv ℝ h) (Metric.ball z₀ δ₀) := fun z hz =>
    ((hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hhx_c : ContinuousOn (partialX h) (Metric.ball z₀ δ₀) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hfd_c
  have hhy_c : ContinuousOn (partialY h) (Metric.ball z₀ δ₀) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hfd_c
  have hgh_c : ContinuousOn (gradSqReal h) (Metric.ball z₀ δ₀) :=
    (hhx_c.pow 2).add (hhy_c.pow 2)
  have hh_diff0 : DifferentiableAt ℝ h z₀ :=
    (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))).differentiableAt (by norm_num)
  -- Step 1: For every `θ` with `cos (θ - α) ≠ 0`, `phaseGradSq w (z₀ + ρ e^{iθ}) → gsq * 1_{cos(θ-α)>0}` as `ρ ↓ 0`!
  have hpt_lim : ∀ θ : ℝ, Real.cos (θ - α) ≠ 0 →
      Tendsto (fun ρ : ℝ => phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (if 0 < Real.cos (θ - α) then gradSqReal h z₀ else 0)) := by
    intro θ hcos_ne
    have hline_d : HasDerivAt (fun ρ : ℝ => h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (‖g‖ * Real.cos (θ - α)) 0 := by
      have h1 := hasDerivAt_polar_radial (v := h) (z₀ := z₀) (ρ := 0) (θ := θ) (by simpa using hh_diff0)
      simpa [hdir_eq θ] using h1
    have hslope : Tendsto (fun ρ : ℝ => h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / ρ)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖g‖ * Real.cos (θ - α))) := by
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hline_d
      refine (hs.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ _
      simp [hh0, div_eq_inv_mul]
    rcases lt_or_gt_of_ne hcos_ne with hcos_neg | hcos_pos
    · rw [if_neg (not_lt.mpr hcos_neg.le)]
      refine tendsto_const_nhds.congr' ?_
      have hev_neg : ∀ᶠ (ρ : ℝ) in 𝓝[>] (0 : ℝ),
          h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / ρ < 0 :=
        hslope.eventually (Iio_mem_nhds (mul_neg_of_pos_of_neg hg_norm_pos hcos_neg))
      filter_upwards [Ioo_mem_nhdsGT hδ₀, hev_neg] with ρ hρ hq
      have hball : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
      have hneg : h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) < 0 :=
        (div_neg_iff.mp hq).resolve_left (fun h => not_lt_of_ge hρ.1.le h.2) |>.1
      have hw0 : w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
        rw [hlocal _ hball, max_eq_right hneg.le]
      symm; unfold phaseGradSq; rw [hw0, if_neg (lt_irrefl 0)]
    · rw [if_pos hcos_pos]
      have hgh_lim : Tendsto (fun ρ : ℝ => gradSqReal h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (𝓝[>] (0 : ℝ)) (𝓝 (gradSqReal h z₀)) := by
        have hcurve : Continuous (fun ρ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
        have h1 : ContinuousAt (fun ρ : ℝ => gradSqReal h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) 0 :=
          ContinuousAt.comp (g := gradSqReal h)
            (f := fun ρ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (by simpa using hgh_c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀)))
            hcurve.continuousAt
        simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
      refine hgh_lim.congr' ?_
      have hev_pos : ∀ᶠ (ρ : ℝ) in 𝓝[>] (0 : ℝ),
          0 < h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / ρ :=
        hslope.eventually (Ioi_mem_nhds (mul_pos hg_norm_pos hcos_pos))
      filter_upwards [Ioo_mem_nhdsGT hδ₀, hev_pos] with ρ hρ hq
      have hball : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
      have hpos : 0 < h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        (div_pos_iff.mp hq).resolve_right (fun h => not_lt_of_ge hρ.1.le h.2) |>.1
      -- Near `z = z₀ + ρ e^{iθ}`, `h > 0` on an open ball inside `B(z₀, δ₀)`, so `w =ᶠ[𝓝 z] h`!
      set z : ℂ := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_open : IsOpen {u ∈ Metric.ball z₀ δ₀ | 0 < h u} := by
        have h1 : IsOpen (Metric.ball z₀ δ₀ ∩ h ⁻¹' Set.Ioi 0) :=
          hh_cd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
        convert h1 using 1; ext u; simp
      have hev_wh : w =ᶠ[𝓝 z] h :=
        Filter.eventually_of_mem (hz_open.mem_nhds ⟨hball, hpos⟩) (fun u hu => by
          rw [hlocal u hu.1, max_eq_left hu.2.le])
      have hw_pos : 0 < w z := by rw [hlocal z hball, max_eq_left hpos.le]; exact hpos
      symm
      unfold phaseGradSq
      rw [if_pos hw_pos]
      simp [gradSqReal, partialX, partialY, hev_wh.fderiv_eq]
  -- Step 2: The zero set `{θ | cos(θ - α) = 0}` is countable, hence measure zero!
  have hae_cos_ne : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))), Real.cos (θ - α) ≠ 0 := by
    have hcount : ({θ : ℝ | Real.cos (θ - α) = 0}).Countable := by
      have hsub : {θ : ℝ | Real.cos (θ - α) = 0} ⊆
          Set.range (fun k : ℤ => α + (2 * (k : ℝ) + 1) * Real.pi / 2) := by
        intro θ hθ
        obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hθ
        exact ⟨k, by linarith⟩
      exact (Set.countable_range _).mono hsub
    have hzero : volume {θ : ℝ | Real.cos (θ - α) = 0} = 0 := hcount.measure_zero volume
    have hzero_r : (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) {θ : ℝ | Real.cos (θ - α) = 0} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hzero) bot_le
    exact ae_iff.mpr (by simpa using hzero_r)
  -- Step 3: By DCT on `[0, 2π]`, `∫₀^{2π} phaseGradSq w (z₀ + ρ e^{iθ}) dθ → π * gradSqReal h z₀`!
  obtain ⟨L, hL0, hL⟩ := hw.grad_bounded (δ₀ / 2) (half_pos hδ₀) (lt_of_lt_of_le (half_lt_self hδ₀) hδR)
  have hcircle_lim : Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * gradSqReal h z₀)) := by
    have htarget : (∫ θ in (0 : ℝ)..(2 * Real.pi), if 0 < Real.cos (θ - α) then gradSqReal h z₀ else 0) =
        Real.pi * gradSqReal h z₀ := by
      have hrew : ∀ θ : ℝ, (if 0 < Real.cos (θ - α) then gradSqReal h z₀ else 0) =
          (if 0 < Real.cos (θ - α) then (1 : ℝ) else 0) * gradSqReal h z₀ := fun θ => by
        split_ifs <;> ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_mul_const, integral_cos_pos_indicator α]
    rw [← htarget]
    refine intervalIntegral_tendsto_of_dominated h2pi_nn (sq_nonneg L) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with ρ hρ
      -- `phaseGradSq w` is pointwise limit of continuous `gradSqReal (regPhase (1/(n+1)) w)`, hence `AEStronglyMeasurable`!
      have hseq : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
      have hlim_seq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall hseq⟩
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := fun (n : ℕ) (θ : ℝ) =>
          phaseGradSq (regPhase (1 / ((n : ℝ) + 1)) w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ?_ ?_
      · intro n
        obtain ⟨hcd, hbounds, _, _⟩ := hw.reg_properties (hseq n)
        have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase (1 / ((n : ℝ) + 1)) w)) (Metric.ball z₀ R) := fun z hz =>
          ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
        have hgs_c : ContinuousOn (gradSqReal (regPhase (1 / ((n : ℝ) + 1)) w)) (Metric.ball z₀ R) :=
          (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
          (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
        have hmaps : MapsTo (fun θ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Set.Ioc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_lt_of_le (lt_trans hρ.2 (half_lt_self hδ₀)) hδR
        have hc : ContinuousOn (fun θ : ℝ => phaseGradSq (regPhase (1 / ((n : ℝ) + 1)) w)
            (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Set.Ioc 0 (2 * Real.pi)) := by
          refine (hgs_c.comp (by fun_prop) hmaps).congr (fun θ hθ => ?_)
          have hz := hmaps hθ
          set z : ℂ := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase (1 / ((n : ℝ) + 1)) w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
            have hmin : IsLocalMin (regPhase (1 / ((n : ℝ) + 1)) w) z := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds u hu).1
            change (0 : ℝ) = gradSqReal (regPhase (1 / ((n : ℝ) + 1)) w) z
            rw [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]; simp
        exact hc.aestronglyMeasurable measurableSet_Ioc
      · refine Filter.Eventually.of_forall (fun θ => ?_)
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_lt_of_le (lt_trans hρ.2 (half_lt_self hδ₀)) hδR
        have hlim_ψ' := (smoothPosApproxDeriv_tendsto (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).comp hlim_seq
        have hprod := (hlim_ψ'.pow 2).mul_const (phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        have htg : (if 0 < w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) then (1 : ℝ) else 0) ^ 2 *
            phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
            phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          unfold phaseGradSq; split_ifs <;> simp
        rw [htg] at hprod
        refine hprod.congr (fun n => ?_)
        obtain ⟨_, hbounds, hgrad, _⟩ := hw.reg_properties (hseq n)
        set z : ℂ := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hphase_eq : phaseGradSq (regPhase (1 / ((n : ℝ) + 1)) w) z =
            gradSqReal (regPhase (1 / ((n : ℝ) + 1)) w) z := by
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase (1 / ((n : ℝ) + 1)) w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
            have hmin : IsLocalMin (regPhase (1 / ((n : ℝ) + 1)) w) z := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds u hu).1
            rw [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]; simp
        rw [hphase_eq, hgrad z hz]; rfl
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with ρ hρ θ _
      rw [Real.norm_eq_abs, abs_of_nonneg (phaseGradSq_nonneg _ _)]
      have hz_c : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall z₀ (δ₀ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2.le
      unfold phaseGradSq; split_ifs with hpos
      · exact hL _ hz_c hpos
      · exact sq_nonneg L
    · filter_upwards [hae_cos_ne] with θ hθ
      exact hpt_lim θ hθ
  -- Step 4: Integrate `circleEnergyDensity w z₀ ρ = ρ * (π * gradSqReal h z₀ + o(1))` over `[0, r]`!
  rw [Metric.tendsto_nhds]
  intro η hη
  have hev_c := (Metric.tendsto_nhds.mp hcircle_lim) η hη
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_c
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hev_c
  set δ2 : ℝ := min δ1 (δ₀ / 2)
  have hδ2_pos : 0 < δ2 := lt_min hδ1_pos (half_pos hδ₀)
  filter_upwards [Ioo_mem_nhdsGT hδ2_pos] with r hr
  have hr0 : 0 < r := hr.1
  have hrR : r < R := lt_of_lt_of_le (lt_of_lt_of_le hr.2 (min_le_right _ _)) (by linarith)
  have hint_0r := (hw.reg_tendsto_all hr0 hrR).2.2.2.2
  have hlo_pt : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      (Real.pi * gradSqReal h z₀ - η) * ρ ≤ circleEnergyDensity w z₀ ρ := by
    intro ρ hρ
    have hρ_mem : dist ρ (0 : ℝ) < δ1 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hρ.1]
      exact lt_of_lt_of_le (lt_trans hρ.2 hr.2) (min_le_left _ _)
    have hdist := hδ1 hρ_mem hρ.1
    rw [Real.dist_eq, abs_lt] at hdist
    unfold circleEnergyDensity
    nlinarith [hρ.1]
  have hhi_pt : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      circleEnergyDensity w z₀ ρ ≤ (Real.pi * gradSqReal h z₀ + η) * ρ := by
    intro ρ hρ
    have hρ_mem : dist ρ (0 : ℝ) < δ1 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hρ.1]
      exact lt_of_lt_of_le (lt_trans hρ.2 hr.2) (min_le_left _ _)
    have hdist := hδ1 hρ_mem hρ.1
    rw [Real.dist_eq, abs_lt] at hdist
    unfold circleEnergyDensity
    nlinarith [hρ.1]
  have hint_id : (∫ ρ in (0 : ℝ)..r, ρ) = r ^ 2 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
      (fun s _ => by have h1 := (hasDerivAt_pow 2 s).div_const 2; convert h1 using 1; ring)
      (continuous_id.intervalIntegrable 0 r)
    rw [hftc]; ring
  have hlo_int : (Real.pi * gradSqReal h z₀ - η) * (r ^ 2 / 2) ≤ dirichletEnergy w z₀ r := by
    have h1 : (∫ ρ in (0 : ℝ)..r, (Real.pi * gradSqReal h z₀ - η) * ρ) ≤ dirichletEnergy w z₀ r := by
      unfold dirichletEnergy
      rw [intervalIntegral.integral_of_le hr0.le, intervalIntegral.integral_of_le hr0.le,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      refine MeasureTheory.setIntegral_mono_on
        (((continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le).mp hint_0r |>.mono_set Set.Ioo_subset_Ioc_self)
        measurableSet_Ioo hlo_pt
    rw [intervalIntegral.integral_const_mul, hint_id] at h1
    exact h1
  have hhi_int : dirichletEnergy w z₀ r ≤ (Real.pi * gradSqReal h z₀ + η) * (r ^ 2 / 2) := by
    have h1 : dirichletEnergy w z₀ r ≤ ∫ ρ in (0 : ℝ)..r, (Real.pi * gradSqReal h z₀ + η) * ρ := by
      unfold dirichletEnergy
      rw [intervalIntegral.integral_of_le hr0.le, intervalIntegral.integral_of_le hr0.le,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le).mp hint_0r |>.mono_set Set.Ioo_subset_Ioc_self)
        (((continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
        measurableSet_Ioo hhi_pt
    rw [intervalIntegral.integral_const_mul, hint_id] at h1
    exact h1
  rw [Real.dist_eq, abs_lt]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hlo_div : (Real.pi / 2) * gradSqReal h z₀ - η / 2 ≤ dirichletEnergy w z₀ r / r ^ 2 := by
    rw [le_div_iff₀ hr2]; linarith
  have hhi_div : dirichletEnergy w z₀ r / r ^ 2 ≤ (Real.pi / 2) * gradSqReal h z₀ + η / 2 := by
    rw [div_le_iff₀ hr2]; linarith
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 4.1(c) — Full Two-Phase ACF Monotonicity & Mean-Square Lower Bound:**
    If `w₁, w₂` are disjoint `IsSubharmonicPhase`s on `B(z₀, R)` agreeing near `z₀` with
    `max (h₁ z) 0` and `max (h₂ z) 0` for `C¹` functions `h₁, h₂` vanishing at `z₀` with nonzero
    gradients `g₁ = |∇h₁(z₀)|`, `g₂ = |∇h₂(z₀)|`, then:
    (1) `J(r) = I_{w₁}(z₀, r) * I_{w₂}(z₀, r) / r⁴` is nondecreasing on `(0, R)`;
    (2) `J(r) → (π / 2)² * g₁² * g₂²` as `r ↓ 0`;
    (3) `(π / 2)² * g₁² * g₂² ≤ J(r)` for all `r ∈ (0, R)`;
    (4) `π * r² * g₁ * g₂ ≤ m_{w₁}(z₀, r) + m_{w₂}(z₀, r)` for all `r ∈ (0, R)`;
    (5) if `w₁, w₂` are also continuous on `closedBall z₀ R`, then
        `π * R² * g₁ * g₂ ≤ m_{w₁}(z₀, R) + m_{w₂}(z₀, R)`. -/
theorem lemma_4_1_c_acf_monotone_and_lower {w₁ w₂ h₁ h₂ : ℂ → ℝ} {z₀ : ℂ} {R δ₀ : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hdisj : ∀ z ∈ Metric.ball z₀ R, w₁ z * w₂ z = 0)
    (hδ₀ : 0 < δ₀) (hδR : δ₀ ≤ R)
    (hh₁_cd : ContDiffOn ℝ 1 h₁ (Metric.ball z₀ δ₀))
    (hh₂_cd : ContDiffOn ℝ 1 h₂ (Metric.ball z₀ δ₀))
    (hh₁0 : h₁ z₀ = 0) (hh₂0 : h₂ z₀ = 0)
    (hg₁_pos : 0 < gradSqReal h₁ z₀) (hg₂_pos : 0 < gradSqReal h₂ z₀)
    (hloc₁ : ∀ z ∈ Metric.ball z₀ δ₀, w₁ z = max (h₁ z) 0)
    (hloc₂ : ∀ z ∈ Metric.ball z₀ δ₀, w₂ z = max (h₂ z) 0) :
    let g₁ : ℝ := Real.sqrt (gradSqReal h₁ z₀)
    let g₂ : ℝ := Real.sqrt (gradSqReal h₂ z₀)
    (∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → r₂ < R →
      dirichletEnergy w₁ z₀ r₁ * dirichletEnergy w₂ z₀ r₁ / r₁ ^ 4 ≤
      dirichletEnergy w₁ z₀ r₂ * dirichletEnergy w₂ z₀ r₂ / r₂ ^ 4) ∧
    Tendsto (fun r => dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r / r ^ 4) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi / 2) ^ 2 * gradSqReal h₁ z₀ * gradSqReal h₂ z₀)) ∧
    (∀ r, 0 < r → r < R →
      (Real.pi / 2) ^ 2 * gradSqReal h₁ z₀ * gradSqReal h₂ z₀ ≤
      dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r / r ^ 4) ∧
    (∀ r, 0 < r → r < R →
      Real.pi * r ^ 2 * g₁ * g₂ ≤ circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r) ∧
    (ContinuousOn w₁ (Metric.closedBall z₀ R) → ContinuousOn w₂ (Metric.closedBall z₀ R) →
      Real.pi * R ^ 2 * g₁ * g₂ ≤ circleMeanSq w₁ z₀ R + circleMeanSq w₂ z₀ R) := by
  intro g₁ g₂
  have hlim₁ := dirichletEnergy_div_sq_tendsto_of_c1_pos hw₁ hδ₀ hδR hh₁_cd hh₁0 hg₁_pos hloc₁
  have hlim₂ := dirichletEnergy_div_sq_tendsto_of_c1_pos hw₂ hδ₀ hδR hh₂_cd hh₂0 hg₂_pos hloc₂
  have hlim_J : Tendsto (fun r => dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r / r ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi / 2) ^ 2 * gradSqReal h₁ z₀ * gradSqReal h₂ z₀)) := by
    have hmul := hlim₁.mul hlim₂
    have htg : (Real.pi / 2 * gradSqReal h₁ z₀) * (Real.pi / 2 * gradSqReal h₂ z₀) =
        (Real.pi / 2) ^ 2 * gradSqReal h₁ z₀ * gradSqReal h₂ z₀ := by ring
    rw [htg] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrne : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    field_simp [hrne]
  -- `dirichletEnergy w₁ z₀ r > 0` and `dirichletEnergy w₂ z₀ r > 0` for ALL `r ∈ (0, R)`!
  have hI₁_pos : ∀ r, 0 < r → r < R → 0 < dirichletEnergy w₁ z₀ r := by
    intro r hr0 hrR
    have hev := hlim₁.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2 * gradSqReal h₁ z₀))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := hev
    set r0 : ℝ := min (r / 2) (δ1 / 2)
    have hr0_pos : 0 < r0 := lt_min (half_pos hr0) (half_pos hδ1_pos)
    have hr0_lt : r0 < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
    have hdiv_pos : 0 < dirichletEnergy w₁ z₀ r0 / r0 ^ 2 :=
      hδ1 (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr0_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ1_pos)) hr0_pos
    have h0_pos : 0 < dirichletEnergy w₁ z₀ r0 := (div_pos_iff_of_pos_right (sq_pos_of_pos hr0_pos)).mp hdiv_pos
    exact lt_of_lt_of_le h0_pos (hw₁.dirichletEnergy_mono hr0_pos hr0_lt.le hrR)
  have hI₂_pos : ∀ r, 0 < r → r < R → 0 < dirichletEnergy w₂ z₀ r := by
    intro r hr0 hrR
    have hev := hlim₂.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2 * gradSqReal h₂ z₀))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := hev
    set r0 : ℝ := min (r / 2) (δ1 / 2)
    have hr0_pos : 0 < r0 := lt_min (half_pos hr0) (half_pos hδ1_pos)
    have hr0_lt : r0 < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
    have hdiv_pos : 0 < dirichletEnergy w₂ z₀ r0 / r0 ^ 2 :=
      hδ1 (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr0_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ1_pos)) hr0_pos
    have h0_pos : 0 < dirichletEnergy w₂ z₀ r0 := (div_pos_iff_of_pos_right (sq_pos_of_pos hr0_pos)).mp hdiv_pos
    exact lt_of_lt_of_le h0_pos (hw₂.dirichletEnergy_mono hr0_pos hr0_lt.le hrR)
  -- (1) Monotonicity of `J(r)` on `(0, R)` from `lemma_4_1_b_multiphase_growth` with `k = 2`!
  have hJ_mono : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → r₂ < R →
      dirichletEnergy w₁ z₀ r₁ * dirichletEnergy w₂ z₀ r₁ / r₁ ^ 4 ≤
      dirichletEnergy w₁ z₀ r₂ * dirichletEnergy w₂ z₀ r₂ / r₂ ^ 4 := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂R
    let wf : Fin 2 → ℂ → ℝ := ![w₁, w₂]
    have hwf : ∀ i : Fin 2, IsSubharmonicPhase (wf i) z₀ R := fun i => by fin_cases i <;> assumption
    have hdj : ∀ i j : Fin 2, i ≠ j → ∀ z ∈ Metric.ball z₀ R, wf i z * wf j z = 0 := by
      intro i j hij z hz
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj z hz
      · rw [mul_comm]; exact hdisj z hz
      · exact absurd rfl hij
    have hIpos : ∀ i : Fin 2, 0 < dirichletEnergy (wf i) z₀ r₁ := fun i => by
      fin_cases i
      · exact hI₁_pos r₁ hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)
      · exact hI₂_pos r₁ hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)
    have hgrow := lemma_4_1_b_multiphase_growth (k := 2) le_rfl hwf hdj hr₁ hr₁₂ hr₂R hIpos
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, wf] at hgrow
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
    have hI₁r₁ := hI₁_pos r₁ hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)
    have hI₂r₁ := hI₂_pos r₁ hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)
    have hpow : (r₂ / r₁) ^ (2 ^ 2) = r₂ ^ 4 / r₁ ^ 4 := by rw [div_pow]; norm_num
    rw [hpow, div_mul_div_comm] at hgrow
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hgrow ⊢
    nlinarith
  -- (3) Lower bound `J(r) ≥ (π / 2)² g₁² g₂²` for all `r ∈ (0, R)`!
  have hJ_ge : ∀ r, 0 < r → r < R →
      (Real.pi / 2) ^ 2 * gradSqReal h₁ z₀ * gradSqReal h₂ z₀ ≤
      dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r / r ^ 4 := by
    intro r hr0 hrR
    refine le_of_tendsto hlim_J ?_
    filter_upwards [Ioo_mem_nhdsGT hr0] with s hs
    exact hJ_mono s r hs.1 hs.2.le hrR
  -- (4) Circle mean-square lower bound `m₁(r) + m₂(r) ≥ π r² g₁ g₂` for all `r ∈ (0, R)`!
  have hmsq_ge : ∀ r, 0 < r → r < R →
      Real.pi * r ^ 2 * g₁ * g₂ ≤ circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r := by
    intro r hr0 hrR
    -- For every `0 < r₁ < r`, integrated flux + AM–GM gives:
    -- `m₁(r) + m₂(r) - (m₁(r₁) + m₂(r₁)) ≥ ∫_{r₁}^r (2/ρ)(I₁(ρ) + I₂(ρ)) dρ ≥ ∫_{r₁}^r 2π g₁ g₂ ρ dρ = π g₁ g₂ (r² - r₁²)`!
    have hstep : ∀ r₁, 0 < r₁ → r₁ < r →
        Real.pi * (r ^ 2 - r₁ ^ 2) * g₁ * g₂ ≤
          (circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r) - (circleMeanSq w₁ z₀ r₁ + circleMeanSq w₂ z₀ r₁) := by
      intro r₁ hr₁ hr₁r
      have hf₁ := lemma_4_1_a_integrated_flux hw₁ hr₁ hr₁r.le hrR
      have hf₂ := lemma_4_1_a_integrated_flux hw₂ hr₁ hr₁r.le hrR
      have hint_w : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R →
          IntervalIntegrable (fun ρ => (2 / ρ) * dirichletEnergy w z₀ ρ) volume r₁ r := by
        intro w hw
        have hint_r := (hw.reg_tendsto_all hr0 hrR).2.2.2.2
        have hcont_I : ContinuousOn (fun ρ => dirichletEnergy w z₀ ρ) (Set.Icc 0 r) := by
          simpa [dirichletEnergy, Set.uIcc_of_le hr0.le] using
            intervalIntegral.continuousOn_primitive_interval' hint_r left_mem_uIcc
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁r.le]
        refine Integrable.mono'
          (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (2 / r₁) * dirichletEnergy w z₀ r) (Set.Ioc r₁ r) volume)
          (((continuousOn_const.div continuousOn_id (fun ρ hρ => (lt_trans hr₁ hρ.1).ne')).aestronglyMeasurable measurableSet_Ioc).mul
            ((hcont_I.mono (fun ρ hρ => ⟨hr₁.le.trans hρ.1.le, hρ.2⟩)).aestronglyMeasurable measurableSet_Ioc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
        have hρ0 : 0 < ρ := lt_trans hr₁ hρ.1
        have hnn := hw.dirichletEnergy_nonneg hρ0.le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
        exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hr₁ hρ.1.le)
          (hw.dirichletEnergy_mono hρ0 hρ.2 hrR) hnn (by positivity)
      have hpt : ∀ ρ ∈ Set.Icc r₁ r,
          2 * Real.pi * g₁ * g₂ * ρ ≤ (2 / ρ) * dirichletEnergy w₁ z₀ ρ + (2 / ρ) * dirichletEnergy w₂ z₀ ρ := by
        intro ρ hρ
        have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁ hρ.1
        have hρR : ρ < R := lt_of_le_of_lt hρ.2 hrR
        have hJ := hJ_ge ρ hρ0 hρR
        have hI1 := hw₁.dirichletEnergy_nonneg hρ0.le
        have hI2 := hw₂.dirichletEnergy_nonneg hρ0.le
        have hg1_sq : g₁ ^ 2 = gradSqReal h₁ z₀ := Real.sq_sqrt hg₁_pos.le
        have hg2_sq : g₂ ^ 2 = gradSqReal h₂ z₀ := Real.sq_sqrt hg₂_pos.le
        have hprod_ge : (Real.pi / 2) ^ 2 * g₁ ^ 2 * g₂ ^ 2 * ρ ^ 4 ≤
            dirichletEnergy w₁ z₀ ρ * dirichletEnergy w₂ z₀ ρ := by
          rw [hg1_sq, hg2_sq]
          exact (le_div_iff₀ (by positivity : 0 < ρ ^ 4)).mp hJ
        have hamgm : 4 * (dirichletEnergy w₁ z₀ ρ * dirichletEnergy w₂ z₀ ρ) ≤
            (dirichletEnergy w₁ z₀ ρ + dirichletEnergy w₂ z₀ ρ) ^ 2 := by
          nlinarith [sq_nonneg (dirichletEnergy w₁ z₀ ρ - dirichletEnergy w₂ z₀ ρ)]
        have hsq : (Real.pi * g₁ * g₂ * ρ ^ 2) ^ 2 ≤ (dirichletEnergy w₁ z₀ ρ + dirichletEnergy w₂ z₀ ρ) ^ 2 := by
          have hrew : (Real.pi * g₁ * g₂ * ρ ^ 2) ^ 2 = 4 * ((Real.pi / 2) ^ 2 * g₁ ^ 2 * g₂ ^ 2 * ρ ^ 4) := by ring
          linarith
        have hsum_ge : Real.pi * g₁ * g₂ * ρ ^ 2 ≤ dirichletEnergy w₁ z₀ ρ + dirichletEnergy w₂ z₀ ρ := by
          nlinarith [hI1, hI2, Real.pi_pos, Real.sqrt_nonneg (gradSqReal h₁ z₀), Real.sqrt_nonneg (gradSqReal h₂ z₀)]
        have hmul := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ 2 / ρ by positivity)
        have hrew2 : (2 / ρ) * (Real.pi * g₁ * g₂ * ρ ^ 2) = 2 * Real.pi * g₁ * g₂ * ρ := by
          field_simp [hρ0.ne']
        have hrew3 : (2 / ρ) * (dirichletEnergy w₁ z₀ ρ + dirichletEnergy w₂ z₀ ρ) =
            (2 / ρ) * dirichletEnergy w₁ z₀ ρ + (2 / ρ) * dirichletEnergy w₂ z₀ ρ := by ring
        linarith
      have hmono := intervalIntegral.integral_mono_on hr₁r.le
        ((by fun_prop : Continuous (fun ρ : ℝ => 2 * Real.pi * g₁ * g₂ * ρ)).intervalIntegrable r₁ r)
        ((hint_w w₁ hw₁).add (hint_w w₂ hw₂)) hpt
      rw [intervalIntegral.integral_add (hint_w w₁ hw₁) (hint_w w₂ hw₂),
        intervalIntegral.integral_const_mul] at hmono
      have hint_id : (∫ ρ in r₁..r, ρ) = (r ^ 2 - r₁ ^ 2) / 2 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
          (fun s _ => by have h1 := (hasDerivAt_pow 2 s).div_const 2; convert h1 using 1; ring)
          (continuous_id.intervalIntegrable r₁ r)
        rw [hftc]; ring
      rw [hint_id] at hmono
      linarith
    -- Pass `r₁ ↓ 0` using `w₁ z₀ = 0`, `w₂ z₀ = 0` so `circleMeanSq w_i z₀ r₁ → 0`!
    have hmsq_zero : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R → w z₀ = 0 →
        Tendsto (fun s => circleMeanSq w z₀ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro w hw hw0
      rw [Metric.tendsto_nhds]
      intro η hη
      have hc0 : ContinuousAt w z₀ := hw.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_trans hr0 hrR)))
      obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp hc0 (Real.sqrt (η / (4 * Real.pi))) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ1_pos (lt_trans hr0 hrR))] with s hs
      have hs0 : 0 < s := hs.1
      have hs_δ1 : s < δ1 := lt_of_lt_of_le hs.2 (min_le_left _ _)
      have hs_R : s < R := lt_of_lt_of_le hs.2 (min_le_right _ _)
      have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 ≤ η / (4 * Real.pi) := by
        intro θ _
        have hd : dist (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) z₀ < δ1 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs_δ1
        have h1 := hδ1 hd
        rw [Real.dist_eq, hw0, sub_zero] at h1
        have hsq := pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
        rw [sq_abs, Real.sq_sqrt (by positivity)] at hsq
        exact hsq.le
      have hc_s : ContinuousOn (fun θ : ℝ => w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        (hw.continuousOn.comp (by fun_prop) (fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs_R)).pow 2
      have hm := intervalIntegral.integral_mono_on h2pi_nn (hc_s.intervalIntegrable_of_Icc h2pi_nn)
        (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      have hnn : 0 ≤ circleMeanSq w z₀ s := intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => sq_nonneg _)
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn]
      unfold circleMeanSq
      have hmul : 2 * Real.pi * (η / (4 * Real.pi)) = η / 2 := by field_simp [Real.pi_pos.ne']; ring
      linarith
    have hw₁0 : w₁ z₀ = 0 := by rw [hloc₁ z₀ (Metric.mem_ball_self hδ₀), hh₁0, max_self]
    have hw₂0 : w₂ z₀ = 0 := by rw [hloc₂ z₀ (Metric.mem_ball_self hδ₀), hh₂0, max_self]
    have hlim_l : Tendsto (fun r₁ : ℝ => Real.pi * (r ^ 2 - r₁ ^ 2) * g₁ * g₂) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.pi * r ^ 2 * g₁ * g₂)) := by
      have h1 : Tendsto (fun r₁ : ℝ => Real.pi * (r ^ 2 - r₁ ^ 2) * g₁ * g₂) (𝓝 (0 : ℝ))
          (𝓝 (Real.pi * (r ^ 2 - 0 ^ 2) * g₁ * g₂)) :=
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_id.pow 2))).mul tendsto_const_nhds).mul tendsto_const_nhds
      simpa using h1.mono_left nhdsWithin_le_nhds
    have hlim_r : Tendsto (fun r₁ : ℝ =>
        (circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r) - (circleMeanSq w₁ z₀ r₁ + circleMeanSq w₂ z₀ r₁))
        (𝓝[>] (0 : ℝ)) (𝓝 (circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r)) := by
      have h1 := (tendsto_const_nhds (x := circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r)).sub
        ((hmsq_zero w₁ hw₁ hw₁0).add (hmsq_zero w₂ hw₂ hw₂0))
      simpa using h1
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr0) (fun r₁ hr₁ => hstep r₁ hr₁.1 hr₁.2))
  -- (5) Boundary continuity `r ↑ R` when `w₁, w₂` are continuous on `closedBall z₀ R`!
  have hmsq_R : ContinuousOn w₁ (Metric.closedBall z₀ R) → ContinuousOn w₂ (Metric.closedBall z₀ R) →
      Real.pi * R ^ 2 * g₁ * g₂ ≤ circleMeanSq w₁ z₀ R + circleMeanSq w₂ z₀ R := by
    intro hc₁ hc₂
    have hR0 : 0 < R := lt_of_lt_of_le hδ₀ hδR
    have hlim_cm : ∀ (w : ℂ → ℝ), ContinuousOn w (Metric.closedBall z₀ R) →
        Tendsto (fun r : ℝ => circleMeanSq w z₀ r) (𝓝[<] R) (𝓝 (circleMeanSq w z₀ R)) := by
      intro w hc
      have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc 0 R ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.closedBall z₀ R) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact h2
      have hF_c : ContinuousOn (fun p : ℝ × ℝ => w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
          (Set.Icc 0 R ×ˢ Set.Icc 0 (2 * Real.pi)) := (hc.comp (by fun_prop) hmaps).pow 2
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_c
      rw [Metric.uniformContinuousOn_iff] at huc
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δu, hδu, hbound⟩ := huc (η / (4 * Real.pi)) (by positivity)
      filter_upwards [Ioo_mem_nhdsLT (show max 0 (R - δu) < R from max_lt hR0 (by linarith))] with r hr
      have hr0 : 0 ≤ r := le_trans (le_max_left _ _) hr.1.le
      have hr_dist : dist r R < δu := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
        have : R - δu < r := lt_of_le_of_lt (le_max_right _ _) hr.1
        linarith
      have hi1 : IntervalIntegrable (fun θ => w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          volume 0 (2 * Real.pi) :=
        (hF_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨⟨hr0, hr.2.le⟩, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hi2 : IntervalIntegrable (fun θ => w (z₀ + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          volume 0 (2 * Real.pi) :=
        (hF_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨⟨hR0.le, le_rfl⟩, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      rw [Real.dist_eq]
      unfold circleMeanSq
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_nn (f := fun θ =>
        w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 -
        w (z₀ + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          |w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 -
           w (z₀ + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2| ≤ η / (4 * Real.pi) := fun θ hθ =>
        (hbound (r, θ) ⟨⟨hr0, hr.2.le⟩, hθ⟩ (R, θ) ⟨⟨hR0.le, le_rfl⟩, hθ⟩ (by simpa [Prod.dist_eq] using hr_dist)).le
      have hmono := intervalIntegral.integral_mono_on h2pi_nn (hi1.sub hi2).abs (intervalIntegrable_const (μ := volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      have hmul : 2 * Real.pi * (η / (4 * Real.pi)) = η / 2 := by field_simp [Real.pi_pos.ne']; ring
      linarith
    have hlim_l : Tendsto (fun r : ℝ => Real.pi * r ^ 2 * g₁ * g₂) (𝓝[<] R)
        (𝓝 (Real.pi * R ^ 2 * g₁ * g₂)) :=
      ((((tendsto_const_nhds.mul (tendsto_id.pow 2)).mul tendsto_const_nhds).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
    have hlim_r := (hlim_cm w₁ hc₁).add (hlim_cm w₂ hc₂)
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hR0) (fun r hr => hmsq_ge r hr.1 hr.2))
  exact ⟨hJ_mono, hlim_J, hJ_ge, hmsq_ge, hmsq_R⟩

/-- **Theorem 1.2 Step 1 — Macroscopic Disc-Average ACF Bound:**
    Integrating Lemma 4.1(c) over `B(z₀, t)` (`0 < t < R`) gives
    `avg_{B(z₀, t)} (w₁² + w₂²) ≥ (g₁ * g₂ * t²) / 4`. -/
theorem lemma_4_1_c_disc_avg_lower {w₁ w₂ : ℂ → ℝ} {z₀ : ℂ} {R t g₁ g₂ : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (ht0 : 0 < t) (htR : t < R) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hmsq : ∀ r, 0 < r → r < R → Real.pi * r ^ 2 * g₁ * g₂ ≤ circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r) :
    g₁ * g₂ * t ^ 2 / 4 ≤ discAvgSq w₁ z₀ t + discAvgSq w₂ z₀ t := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint_w : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R →
      IntervalIntegrable (fun ρ => ρ * circleMeanSq w z₀ ρ) volume 0 t := by
    intro w hw
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 t ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_of_le_of_lt h2 htR
    have hint_p : Integrable (fun p : ℝ × ℝ =>
        p.1 * w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
        ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact ((continuous_fst.continuousOn.mul ((hw.continuousOn.comp (by fun_prop) hmaps).pow 2)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le]
    refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
    unfold circleMeanSq
    rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
  have hpt : ∀ ρ ∈ Set.Icc (0 : ℝ) t,
      Real.pi * g₁ * g₂ * ρ ^ 3 ≤ ρ * circleMeanSq w₁ z₀ ρ + ρ * circleMeanSq w₂ z₀ ρ := by
    intro ρ hρ
    rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
    · simp
    · have h1 := hmsq ρ hρ0 (lt_of_le_of_lt hρ.2 htR)
      nlinarith
  have hmono := intervalIntegral.integral_mono_on ht0.le
    ((by fun_prop : Continuous (fun ρ : ℝ => Real.pi * g₁ * g₂ * ρ ^ 3)).intervalIntegrable 0 t)
    ((hint_w w₁ hw₁).add (hint_w w₂ hw₂)) hpt
  rw [intervalIntegral.integral_add (hint_w w₁ hw₁) (hint_w w₂ hw₂),
    intervalIntegral.integral_const_mul] at hmono
  have hint_r3 : (∫ ρ in (0 : ℝ)..t, ρ ^ 3) = t ^ 4 / 4 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => s ^ 4 / 4) (f' := fun s => s ^ 3)
      (fun s _ => by have h1 := (hasDerivAt_pow 4 s).div_const 4; convert h1 using 1; ring)
      ((continuous_pow 3).intervalIntegrable 0 t)
    rw [hftc]; ring
  rw [hint_r3] at hmono
  unfold discAvgSq
  rw [← mul_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < Real.pi * t ^ 2)]
  nlinarith [Real.pi_pos]

/-- **Theorem 1.2 Step 2 — Physical-Scale Annulus-Average ACF Bound:**
    If `J = I_{w₁}(z₀, s) * I_{w₂}(z₀, s) / s⁴` (`0 < s ≤ T < R`) and `J(r) ≥ J` on `[s, T]`, then
    `avg_{B(z₀, T)} (w₁² + w₂²) ≥ (√J / (2 π)) * T² * (1 - s² / T²)²`. -/
theorem lemma_4_1_c_annulus_avg_lower {w₁ w₂ : ℂ → ℝ} {z₀ : ℂ} {R s T J : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hs0 : 0 < s) (hsT : s ≤ T) (hTR : T < R) (hJ0 : 0 ≤ J)
    (hJ_ge : ∀ r, s ≤ r → r ≤ T → J * r ^ 4 ≤ dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r) :
    (Real.sqrt J / (2 * Real.pi)) * T ^ 2 * (1 - s ^ 2 / T ^ 2) ^ 2 ≤
      discAvgSq w₁ z₀ T + discAvgSq w₂ z₀ T := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hT0 : 0 < T := lt_of_lt_of_le hs0 hsT
  -- Step 1: For every `ρ ∈ [s, T]`, `m₁(ρ) + m₂(ρ) ≥ 2 √J (ρ² - s²)` via integrated flux + AM–GM!
  have hmsq_ρ : ∀ ρ ∈ Set.Icc s T,
      2 * Real.sqrt J * (ρ ^ 2 - s ^ 2) ≤ circleMeanSq w₁ z₀ ρ + circleMeanSq w₂ z₀ ρ := by
    intro ρ hρ
    have hρR : ρ < R := lt_of_le_of_lt hρ.2 hTR
    have hf₁ := lemma_4_1_a_integrated_flux hw₁ hs0 hρ.1 hρR
    have hf₂ := lemma_4_1_a_integrated_flux hw₂ hs0 hρ.1 hρR
    have hm₁_nn : 0 ≤ circleMeanSq w₁ z₀ s := intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => sq_nonneg _)
    have hm₂_nn : 0 ≤ circleMeanSq w₂ z₀ s := intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => sq_nonneg _)
    have hint_w : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R →
        IntervalIntegrable (fun r => (2 / r) * dirichletEnergy w z₀ r) volume s ρ := by
      intro w hw
      have hρ0 : 0 < ρ := lt_of_lt_of_le hs0 hρ.1
      have hint_ρ := (hw.reg_tendsto_all hρ0 hρR).2.2.2.2
      have hcont_I : ContinuousOn (fun r => dirichletEnergy w z₀ r) (Set.Icc 0 ρ) := by
        simpa [dirichletEnergy, Set.uIcc_of_le hρ0.le] using
          intervalIntegral.continuousOn_primitive_interval' hint_ρ left_mem_uIcc
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.1]
      refine Integrable.mono'
        (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (2 / s) * dirichletEnergy w z₀ ρ) (Set.Ioc s ρ) volume)
        (((continuousOn_const.div continuousOn_id (fun r hr => (lt_trans hs0 hr.1).ne')).aestronglyMeasurable measurableSet_Ioc).mul
          ((hcont_I.mono (fun r hr => ⟨hs0.le.trans hr.1.le, hr.2⟩)).aestronglyMeasurable measurableSet_Ioc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 < r := lt_trans hs0 hr.1
      have hnn := hw.dirichletEnergy_nonneg hr0.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hs0 hr.1.le)
        (hw.dirichletEnergy_mono hr0 hr.2 hρR) hnn (by positivity)
    have hpt : ∀ r ∈ Set.Icc s ρ,
        4 * Real.sqrt J * r ≤ (2 / r) * dirichletEnergy w₁ z₀ r + (2 / r) * dirichletEnergy w₂ z₀ r := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hs0 hr.1
      have hprod := hJ_ge r hr.1 (hr.2.trans hρ.2)
      have hI1 := hw₁.dirichletEnergy_nonneg hr0.le
      have hI2 := hw₂.dirichletEnergy_nonneg hr0.le
      have hamgm : 4 * (dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r) ≤
          (dirichletEnergy w₁ z₀ r + dirichletEnergy w₂ z₀ r) ^ 2 := by
        nlinarith [sq_nonneg (dirichletEnergy w₁ z₀ r - dirichletEnergy w₂ z₀ r)]
      have hsq : (2 * Real.sqrt J * r ^ 2) ^ 2 ≤ (dirichletEnergy w₁ z₀ r + dirichletEnergy w₂ z₀ r) ^ 2 := by
        have h1 : (2 * Real.sqrt J * r ^ 2) ^ 2 = 4 * (J * r ^ 4) := by
          have hs := Real.sq_sqrt hJ0
          linear_combination 4 * r ^ 4 * hs
        linarith
      have hsum : 2 * Real.sqrt J * r ^ 2 ≤ dirichletEnergy w₁ z₀ r + dirichletEnergy w₂ z₀ r := by
        nlinarith [hI1, hI2, Real.sqrt_nonneg J]
      have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 / r by positivity)
      have hrew1 : (2 / r) * (2 * Real.sqrt J * r ^ 2) = 4 * Real.sqrt J * r := by
        field_simp [hr0.ne']; ring
      have hrew2 : (2 / r) * (dirichletEnergy w₁ z₀ r + dirichletEnergy w₂ z₀ r) =
          (2 / r) * dirichletEnergy w₁ z₀ r + (2 / r) * dirichletEnergy w₂ z₀ r := by ring
      linarith
    have hmono := intervalIntegral.integral_mono_on hρ.1
      ((by fun_prop : Continuous (fun r : ℝ => 4 * Real.sqrt J * r)).intervalIntegrable s ρ)
      ((hint_w w₁ hw₁).add (hint_w w₂ hw₂)) hpt
    rw [intervalIntegral.integral_add (hint_w w₁ hw₁) (hint_w w₂ hw₂),
      intervalIntegral.integral_const_mul] at hmono
    have hint_r : (∫ r in s..ρ, r) = (ρ ^ 2 - s ^ 2) / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => u ^ 2 / 2) (f' := fun u => u)
        (fun u _ => by have h1 := (hasDerivAt_pow 2 u).div_const 2; convert h1 using 1; ring)
        (continuous_id.intervalIntegrable s ρ)
      rw [hftc]; ring
    rw [hint_r] at hmono
    linarith
  -- Step 2: Multiply by `ρ` and integrate over `[s, T] ⊆ [0, T]`!
  have hint_w : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R →
      IntervalIntegrable (fun ρ => ρ * circleMeanSq w z₀ ρ) volume 0 T := by
    intro w hw
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 T ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_of_le_of_lt h2 hTR
    have hint_p : Integrable (fun p : ℝ × ℝ =>
        p.1 * w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
        ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact ((continuous_fst.continuousOn.mul ((hw.continuousOn.comp (by fun_prop) hmaps).pow 2)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le]
    refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
    unfold circleMeanSq
    rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
  have hi_sum := (hint_w w₁ hw₁).add (hint_w w₂ hw₂)
  have hi_0s := hi_sum.mono_set (by
    rw [Set.uIcc_of_le hs0.le, Set.uIcc_of_le hT0.le]; exact fun x hx => ⟨hx.1, hx.2.trans hsT⟩)
  have hi_sT := hi_sum.mono_set (by
    rw [Set.uIcc_of_le hsT, Set.uIcc_of_le hT0.le]; exact fun x hx => ⟨hs0.le.trans hx.1, hx.2⟩)
  have hnn_0s : 0 ≤ ∫ ρ in (0 : ℝ)..s, (ρ * circleMeanSq w₁ z₀ ρ + ρ * circleMeanSq w₂ z₀ ρ) :=
    intervalIntegral.integral_nonneg hs0.le (fun ρ hρ => add_nonneg
      (mul_nonneg hρ.1 (intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => sq_nonneg _)))
      (mul_nonneg hρ.1 (intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => sq_nonneg _))))
  have hmono_sT := intervalIntegral.integral_mono_on hsT
    ((by fun_prop : Continuous (fun ρ : ℝ => 2 * Real.sqrt J * (ρ * (ρ ^ 2 - s ^ 2)))).intervalIntegrable s T)
    hi_sT
    (fun ρ hρ => by
      have h1 := hmsq_ρ ρ hρ
      have hρ0 : 0 ≤ ρ := hs0.le.trans hρ.1
      nlinarith)
  rw [intervalIntegral.integral_const_mul] at hmono_sT
  have hint_poly : (∫ ρ in s..T, ρ * (ρ ^ 2 - s ^ 2)) = (T ^ 2 - s ^ 2) ^ 2 / 4 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => (u ^ 2 - s ^ 2) ^ 2 / 4) (f' := fun u => u * (u ^ 2 - s ^ 2))
      (fun u _ => by
        have h1 := (((hasDerivAt_pow 2 u).sub_const (s ^ 2)).pow 2).div_const 4
        convert h1 using 1; ring)
      ((continuous_id.mul ((continuous_pow 2).sub continuous_const)).intervalIntegrable s T)
    rw [hftc]; ring
  rw [hint_poly] at hmono_sT
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0s hi_sT
  rw [intervalIntegral.integral_add (hint_w w₁ hw₁) (hint_w w₂ hw₂)] at hsplit
  have htotal : (Real.sqrt J / 2) * (T ^ 2 - s ^ 2) ^ 2 ≤
      (∫ ρ in (0 : ℝ)..T, ρ * circleMeanSq w₁ z₀ ρ) + (∫ ρ in (0 : ℝ)..T, ρ * circleMeanSq w₂ z₀ ρ) := by
    linarith
  unfold discAvgSq
  rw [← mul_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < Real.pi * T ^ 2)]
  have hrew : (Real.sqrt J / (2 * Real.pi)) * T ^ 2 * (1 - s ^ 2 / T ^ 2) ^ 2 * (Real.pi * T ^ 2) =
      (Real.sqrt J / 2) * (T ^ 2 - s ^ 2) ^ 2 := by
    field_simp [hT0.ne', Real.pi_pos.ne']
  linarith

end DualSmale.Proofs
end
end
