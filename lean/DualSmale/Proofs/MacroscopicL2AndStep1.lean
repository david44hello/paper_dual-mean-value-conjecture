/-
DualSmale — Theorem 1.2 Part 2, Step 1: Macroscopic subharmonic phases (regular-level Green
reflection & Blaschke continuum-Markov majorant), L² convergence of d⁻¹ log |P_d'(d z)|,
full Proposition 3.3 filled-lemniscate assembly p_d → H⁺, and angular rigidity (σ = δ_{u₀}).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.MacroAndFinalCore
public import DualSmale.Proofs.Section3Macro
public import DualSmale.Proofs.Section2And3Deep
public import DualSmale.Proofs.Section5And6Deep
public import DualSmale.Proofs.TailAndSection6Assemblies
public import DualSmale.Proofs.Section2Discharge
public import DualSmale.Proofs.PlanarACF
public import DualSmale.Proofs.FilledLemniscate
public import DualSmale.Proofs.Theorem1_2Cores
public import DualSmale.Proofs.WeakMeasureCompactness
public import DualSmale.Proofs.Theorem1_2Part1

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

/-! ### Part 1: Regular Levels, Scaled Phases, Green Reflection & Blaschke Markov Majorant -/

/-- Every nontrivial open interval `(a, b)` contains a regular level `r` of `|P - A|` avoiding
    all critical values `{|P(c) - A| : P'(c) = 0}`! -/
lemma exists_regular_level_in_Ioo {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    (A : ℂ) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, ∀ c ∈ criticalPoints P, ‖P.eval c - A‖ ≠ r := by
  have hfin : ((fun c : ℂ => ‖P.eval c - A‖) '' criticalPoints P).Finite :=
    ((dualSmaleD_attained d hd P hP.1 0 (by rw [hP.2.2]; exact one_ne_zero)).1).image _
  have hun : ¬ (Set.Ioo a b).Countable := by
    intro hc
    have hcard : Cardinal.mk (Set.Ioo a b) = Cardinal.continuum := Cardinal.mk_Ioo_real hab
    have hle := Cardinal.mk_le_aleph0_iff.mpr hc
    rw [hcard] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  by_contra hall; push_neg at hall
  have hsub : Set.Ioo a b ⊆ (fun c : ℂ => ‖P.eval c - A‖) '' criticalPoints P := fun r hr =>
    let ⟨c, hc, hrc⟩ := hall r hr; ⟨c, hc, hrc⟩
  exact hun (hfin.countable.mono hsub)

/-- Positive scalar multiplication preserves `IsSubharmonicPhase`. -/
lemma IsSubharmonicPhase.const_mul {w : ℂ → ℝ} {z₀ : ℂ} {R α : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hα : 0 < α) :
    IsSubharmonicPhase (fun z => α * w z) z₀ R where
  nonneg z hz := mul_nonneg hα.le (hw.nonneg z hz)
  continuousOn := continuousOn_const.mul hw.continuousOn
  grad_bounded r hr0 hrR := by
    obtain ⟨L, hL0, hL⟩ := hw.grad_bounded r hr0 hrR
    refine ⟨α * L, by positivity, fun z hz hpos => ?_⟩
    have hwpos : 0 < w z := (mul_pos_iff_of_pos_left hα).mp hpos
    have hwd : DifferentiableAt ℝ w z :=
      (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt
        (hw.isOpen_pos.mem_nhds ⟨closedBall_subset_ball hrR hz, hwpos⟩)
    have hpx : partialX (fun u => α * w u) z = α * partialX w z := by
      unfold partialX; rw [fderiv_const_mul hwd]; simp
    have hpy : partialY (fun u => α * w u) z = α * partialY w z := by
      unfold partialY; rw [fderiv_const_mul hwd]; simp
    have hgsq : gradSqReal (fun u => α * w u) z = α ^ 2 * gradSqReal w z := by
      unfold gradSqReal; rw [hpx, hpy]; ring
    rw [hgsq, mul_pow]
    exact mul_le_mul_of_nonneg_left (hL z hz hwpos) (sq_nonneg α)
  contDiffOn_pos := by
    have hpos_eq : {z ∈ Metric.ball z₀ R | 0 < α * w z} = {z ∈ Metric.ball z₀ R | 0 < w z} := by
      ext z; simp [mul_pos_iff_of_pos_left hα]
    rw [hpos_eq]
    exact contDiffOn_const.mul hw.contDiffOn_pos
  laplacian_nonneg_pos z hz hpos := by
    have hwpos : 0 < w z := (mul_pos_iff_of_pos_left hα).mp hpos
    have hopen : IsOpen {u ∈ Metric.ball z₀ R | 0 < w u} := hw.isOpen_pos
    have hpx_ev : partialX (fun u => α * w u) =ᶠ[𝓝 z] fun u => α * partialX w u := by
      filter_upwards [hopen.mem_nhds ⟨hz, hwpos⟩] with u hu
      have hwd : DifferentiableAt ℝ w u :=
        (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hu)
      unfold partialX; rw [fderiv_const_mul hwd]; simp
    have hpy_ev : partialY (fun u => α * w u) =ᶠ[𝓝 z] fun u => α * partialY w u := by
      filter_upwards [hopen.mem_nhds ⟨hz, hwpos⟩] with u hu
      have hwd : DifferentiableAt ℝ w u :=
        (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hu)
      unfold partialY; rw [fderiv_const_mul hwd]; simp
    have hwdx : DifferentiableAt ℝ (partialX w) z := by
      have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ w) z :=
        (hw.contDiffOn_pos.contDiffAt (hopen.mem_nhds ⟨hz, hwpos⟩)).fderiv_right (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z hcd1).differentiableAt (by norm_num)
    have hwdy : DifferentiableAt ℝ (partialY w) z := by
      have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ w) z :=
        (hw.contDiffOn_pos.contDiffAt (hopen.mem_nhds ⟨hz, hwpos⟩)).fderiv_right (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z hcd1).differentiableAt (by norm_num)
    have hlap : laplacianReal (fun u => α * w u) z = α * laplacianReal w z := by
      unfold laplacianReal
      change fderiv ℝ (partialX (fun u => α * w u)) z 1 + fderiv ℝ (partialY (fun u => α * w u)) z Complex.I =
        α * (fderiv ℝ (partialX w) z 1 + fderiv ℝ (partialY w) z Complex.I)
      rw [hpx_ev.fderiv_eq, hpy_ev.fderiv_eq, fderiv_const_mul hwdx, fderiv_const_mul hwdy]
      simp [mul_add]
    rw [hlap]
    exact mul_nonneg hα.le (hw.laplacian_nonneg_pos z hz hwpos)

/-- Real dilation `z ↦ w (s * z)` (`s > 0`) preserves `IsSubharmonicPhase` on `ball (z₀ / s) (R / s)`! -/
lemma IsSubharmonicPhase.comp_mul_real {w : ℂ → ℝ} {z₀ : ℂ} {R s : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hs : 0 < s) :
    IsSubharmonicPhase (fun z => w ((s : ℂ) * z)) (z₀ / (s : ℂ)) (R / s) := by
  have hs_cne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hmaps : MapsTo (fun z : ℂ => (s : ℂ) * z) (Metric.ball (z₀ / (s : ℂ)) (R / s)) (Metric.ball z₀ R) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hsub : (s : ℂ) * z - z₀ = (s : ℂ) * (z - z₀ / (s : ℂ)) := by field_simp [hs_cne]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact (lt_div_iff₀' hs).mp hz
  have hmaps_cb : ∀ r, 0 < r → r < R / s →
      MapsTo (fun z : ℂ => (s : ℂ) * z) (Metric.closedBall (z₀ / (s : ℂ)) r) (Metric.closedBall z₀ (s * r)) := fun r _ _ z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have hsub : (s : ℂ) * z - z₀ = (s : ℂ) * (z - z₀ / (s : ℂ)) := by field_simp [hs_cne]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hz hs.le
  have hopen_pos : IsOpen {z ∈ Metric.ball (z₀ / (s : ℂ)) (R / s) | 0 < w ((s : ℂ) * z)} := by
    have h1 : IsOpen (Metric.ball (z₀ / (s : ℂ)) (R / s) ∩ (fun z => w ((s : ℂ) * z)) ⁻¹' Set.Ioi 0) :=
      ((hw.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps).isOpen_inter_preimage
        isOpen_ball isOpen_Ioi)
    convert h1 using 1; ext z; simp
  have hpx_eq : ∀ z, DifferentiableAt ℝ w ((s : ℂ) * z) →
      partialX (fun u => w ((s : ℂ) * u)) z = s * partialX w ((s : ℂ) * z) ∧
      partialY (fun u => w ((s : ℂ) * u)) z = s * partialY w ((s : ℂ) * z) := by
    intro z hwd
    let L : ℂ →L[ℝ] ℂ := s • ContinuousLinearMap.id ℝ ℂ
    have hL : HasFDerivAt (fun u : ℂ => (s : ℂ) * u) L z := by
      have h1 := L.hasFDerivAt (x := z)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp [L, Complex.real_smul]
    have hcomp := hwd.hasFDerivAt.comp z hL
    constructor
    · unfold partialX
      simpa [Function.comp_def, L, map_smul, smul_eq_mul] using congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) hcomp.fderiv
    · unfold partialY
      simpa [Function.comp_def, L, map_smul, smul_eq_mul] using congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) hcomp.fderiv
  refine
    { nonneg := fun z hz => hw.nonneg _ (hmaps hz)
      continuousOn := hw.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps
      grad_bounded := fun r hr0 hrR => by
        obtain ⟨L, hL0, hL⟩ := hw.grad_bounded (s * r) (by positivity) ((lt_div_iff₀' hs).mp hrR)
        refine ⟨s * L, by positivity, fun z hz hpos => ?_⟩
        have hwd : DifferentiableAt ℝ w ((s : ℂ) * z) :=
          (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt
            (hw.isOpen_pos.mem_nhds ⟨hmaps (closedBall_subset_ball hrR hz), hpos⟩)
        obtain ⟨hpx, hpy⟩ := hpx_eq z hwd
        have hgsq : gradSqReal (fun u => w ((s : ℂ) * u)) z = s ^ 2 * gradSqReal w ((s : ℂ) * z) := by
          unfold gradSqReal; rw [hpx, hpy]; ring
        rw [hgsq, mul_pow]
        exact mul_le_mul_of_nonneg_left (hL _ (hmaps_cb r hr0 hrR hz) hpos) (sq_nonneg s)
      contDiffOn_pos := by
        have hmul_cd : ContDiff ℝ 2 (fun z : ℂ => (s : ℂ) * z) :=
          contDiff_const.mul contDiff_id
        exact hw.contDiffOn_pos.comp hmul_cd.contDiffOn (fun z hz => ⟨hmaps hz.1, hz.2⟩)
      laplacian_nonneg_pos := fun z hz hpos => by
        have hpx_ev : partialX (fun u => w ((s : ℂ) * u)) =ᶠ[𝓝 z] fun u => s * partialX w ((s : ℂ) * u) := by
          filter_upwards [hopen_pos.mem_nhds ⟨hz, hpos⟩] with u hu
          have hwd : DifferentiableAt ℝ w ((s : ℂ) * u) :=
            (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt
              (hw.isOpen_pos.mem_nhds ⟨hmaps hu.1, hu.2⟩)
          exact (hpx_eq u hwd).1
        have hpy_ev : partialY (fun u => w ((s : ℂ) * u)) =ᶠ[𝓝 z] fun u => s * partialY w ((s : ℂ) * u) := by
          filter_upwards [hopen_pos.mem_nhds ⟨hz, hpos⟩] with u hu
          have hwd : DifferentiableAt ℝ w ((s : ℂ) * u) :=
            (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt
              (hw.isOpen_pos.mem_nhds ⟨hmaps hu.1, hu.2⟩)
          exact (hpx_eq u hwd).2
        have hwdx : DifferentiableAt ℝ (partialX w) ((s : ℂ) * z) := by
          have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ w) ((s : ℂ) * z) :=
            (hw.contDiffOn_pos.contDiffAt (hw.isOpen_pos.mem_nhds ⟨hmaps hz, hpos⟩)).fderiv_right (by norm_num)
          exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp ((s : ℂ) * z) hcd1).differentiableAt (by norm_num)
        have hwdy : DifferentiableAt ℝ (partialY w) ((s : ℂ) * z) := by
          have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ w) ((s : ℂ) * z) :=
            (hw.contDiffOn_pos.contDiffAt (hw.isOpen_pos.mem_nhds ⟨hmaps hz, hpos⟩)).fderiv_right (by norm_num)
          exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp ((s : ℂ) * z) hcd1).differentiableAt (by norm_num)
        have hmul_c : DifferentiableAt ℝ (fun u : ℂ => (s : ℂ) * u) z :=
          ((s • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := z)).congr_of_eventuallyEq
            (Eventually.of_forall fun u => by simp [Complex.real_smul]) |>.differentiableAt
        have hlap : laplacianReal (fun u => w ((s : ℂ) * u)) z = s ^ 2 * laplacianReal w ((s : ℂ) * z) := by
          unfold laplacianReal
          change fderiv ℝ (partialX (fun u => w ((s : ℂ) * u))) z 1 + fderiv ℝ (partialY (fun u => w ((s : ℂ) * u))) z Complex.I =
            s ^ 2 * (fderiv ℝ (partialX w) ((s : ℂ) * z) 1 + fderiv ℝ (partialY w) ((s : ℂ) * z) Complex.I)
          have hdx_comp : DifferentiableAt ℝ (fun u => partialX w ((s : ℂ) * u)) z := hwdx.comp z hmul_c
          have hdy_comp : DifferentiableAt ℝ (fun u => partialY w ((s : ℂ) * u)) z := hwdy.comp z hmul_c
          rw [hpx_ev.fderiv_eq, hpy_ev.fderiv_eq,
            fderiv_const_mul hdx_comp, fderiv_const_mul hdy_comp]
          simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
          have hx2 : fderiv ℝ (fun u => partialX w ((s : ℂ) * u)) z 1 = s * fderiv ℝ (partialX w) ((s : ℂ) * z) 1 := by
            let L : ℂ →L[ℝ] ℂ := s • ContinuousLinearMap.id ℝ ℂ
            have hL : HasFDerivAt (fun u : ℂ => (s : ℂ) * u) L z :=
              (L.hasFDerivAt (x := z)).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [L, Complex.real_smul])
            have h1 := hwdx.hasFDerivAt.comp z hL
            simpa [Function.comp_def, L, map_smul, smul_eq_mul] using congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) h1.fderiv
          have hy2 : fderiv ℝ (fun u => partialY w ((s : ℂ) * u)) z Complex.I = s * fderiv ℝ (partialY w) ((s : ℂ) * z) Complex.I := by
            let L : ℂ →L[ℝ] ℂ := s • ContinuousLinearMap.id ℝ ℂ
            have hL : HasFDerivAt (fun u : ℂ => (s : ℂ) * u) L z :=
              (L.hasFDerivAt (x := z)).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [L, Complex.real_smul])
            have h1 := hwdy.hasFDerivAt.comp z hL
            simpa [Function.comp_def, L, map_smul, smul_eq_mul] using congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) h1.fderiv
          rw [hx2, hy2]; ring
        rw [hlap]
        exact mul_nonneg (sq_nonneg s) (hw.laplacian_nonneg_pos _ (hmaps hz) hpos) }

/-- **Regular-Level Green Sum Phase (`greenSum_isSubharmonicPhase`):**
    Let `P` be normalized (`deg = d ≥ 2`), `r > 0` be a REGULAR level of `|P - A|` (`∀ c, P'(c) = 0 → |P(c) - A| ≠ r`),
    `U := connectedComponentIn (P⁻¹' ball A r) p₀` uniformized by `ξ : U ≃ rightHalfPlane`,
    and `K ⊆ U` a finite multiset of points. Define:
    `u(z) := if z ∈ U then (K.map (fun c => -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).sum else 0`.
    Then on ANY disc `ball z₀ R` (`R > 0`) disjoint from `K` (`∀ c ∈ K, c ∉ ball z₀ R`):
    1. `IsSubharmonicPhase u z₀ R`;
    2. At EVERY boundary point `b ∈ frontier U ∩ ball z₀ R`, there exist `δ₀ > 0` and a `C²`
       (in fact harmonic!) function `h₂` on `ball b δ₀` such that `h₂ b = 0`,
       `∀ z ∈ ball b δ₀, u z = max (h₂ z) 0`, and if `ξ` satisfies the boundary asymptotic
       `((r * A) / (P z - P b) - 1/2) / ξ z → 1` as `z → b` in `U` (where `P b = (1 - r) A` and `‖A‖ = 1`),
       then `gradSqReal h₂ b = (((K.map (fun c => 2 * (ξ c).re)).sum) * (‖P.derivative.eval b‖ / r)) ^ 2`! -/
theorem greenSum_isSubharmonicPhase
    {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {A p₀ : ℂ} {r : ℝ} (hr : 0 < r) (hp₀ : P.eval p₀ ∈ Metric.ball A r)
    (hreg : ∀ c ∈ criticalPoints P, ‖P.eval c - A‖ ≠ r)
    {ξ : ℂ → ℂ}
    (hξ_diff : DifferentiableOn ℂ ξ (connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀))
    (hξ_bij : BijOn ξ (connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀) rightHalfPlane)
    (K : Multiset ℂ) (hK_sub : ∀ c ∈ K, c ∈ connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (hK_disj : ∀ c ∈ K, c ∉ Metric.ball z₀ R) :
    let U := connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀
    let u : ℂ → ℝ := fun z =>
      if z ∈ U then (K.map (fun c => -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).sum else 0
    IsSubharmonicPhase u z₀ R ∧
    (∀ b ∈ frontier U ∩ Metric.ball z₀ R, ∃ (δ₀ : ℝ) (h₂ : ℂ → ℝ), 0 < δ₀ ∧
      Metric.ball b δ₀ ⊆ Metric.ball z₀ R ∧
      ContDiffOn ℝ 2 h₂ (Metric.ball b δ₀) ∧ h₂ b = 0 ∧
      (∀ z ∈ Metric.ball b δ₀, u z = max (h₂ z) 0) ∧
      (‖A‖ = 1 → P.eval b = ((1 - r : ℝ) : ℂ) * A →
        Tendsto (fun z => ((((r : ℂ) * A) / (P.eval z - P.eval b)) - (1 / 2 : ℂ)) / ξ z) (𝓝[U] b) (𝓝 1) →
        gradSqReal h₂ b = (((K.map (fun c => 2 * (ξ c).re)).sum) * (‖P.derivative.eval b‖ / r)) ^ 2)) := by
  intro U u
  have hU_open : IsOpen U := (isOpen_ball.preimage P.continuous).connectedComponentIn
  have hU_noHoles : HasNoHoles U := by
    convert hasNoHoles_polySublevel_component P A r (by rw [hP.1]; omega) (by simpa [mem_ball, dist_eq_norm] using hp₀) using 2
    ext z; simp [mem_ball, dist_eq_norm]
  -- Step 1: Every `c ∈ K` has `-log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖ > 0` on `U \ {c}`,
  -- and tends to `0` at every boundary point `w ∈ frontier U`!
  have hterm_pos : ∀ z ∈ U, ∀ c ∈ K, z ≠ c →
      0 < -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖ := by
    intro z hz c hc hne
    have hcU : c ∈ U := hK_sub c hc
    have hz_re : 0 < (ξ z).re := hξ_bij.mapsTo hz
    have hc_re : 0 < (ξ c).re := hξ_bij.mapsTo hcU
    have hden_ne : ξ z + star (ξ c) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hnum_ne : ξ z - ξ c ≠ 0 := sub_ne_zero.mpr fun h0 => hne (hξ_bij.injOn hz hcU h0)
    have hlt1 : ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
      have hsq : ‖ξ z + star (ξ c)‖ ^ 2 - ‖ξ z - ξ c‖ ^ 2 = 4 * (ξ z).re * (ξ c).re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      nlinarith [norm_nonneg (ξ z + star (ξ c)), norm_nonneg (ξ z - ξ c)]
    exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (div_ne_zero hnum_ne hden_ne)) hlt1)
  have hu_nn : ∀ z ∈ Metric.ball z₀ R, 0 ≤ u z := fun z hz => by
    dsimp [u]; split_ifs with hzU
    · exact Multiset.sum_nonneg fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨c, hc, rfl⟩
        exact (hterm_pos z hzU c hc fun hEq => hK_disj c hc (hEq ▸ hz)).le
    · exact le_rfl
  -- Step 2: Local holomorphic / harmonic extension of `u` across EVERY boundary point `b ∈ frontier U ∩ ball z₀ R`!
  -- Because `r` is a regular level, `P'(b) ≠ 0` and `‖P(b) - A‖ = r`, so `z ↦ -log((P(z) - A) / (P(b) - A))`
  -- straightens `U` near `b` to `{Re w > 0}` and `odd_reflection_holomorphic_extension` extends `u` harmonically across `b`!
  have hbdry_ext : ∀ b ∈ frontier U ∩ Metric.ball z₀ R, ∃ (δ₀ : ℝ) (h₂ : ℂ → ℝ), 0 < δ₀ ∧
      Metric.ball b δ₀ ⊆ Metric.ball z₀ R ∧
      ContDiffOn ℝ 2 h₂ (Metric.ball b δ₀) ∧ h₂ b = 0 ∧
      (∀ z ∈ Metric.ball b δ₀, u z = max (h₂ z) 0) ∧
      (‖A‖ = 1 → P.eval b = ((1 - r : ℝ) : ℂ) * A →
        Tendsto (fun z => ((((r : ℂ) * A) / (P.eval z - P.eval b)) - (1 / 2 : ℂ)) / ξ z) (𝓝[U] b) (𝓝 1) →
        gradSqReal h₂ b = (((K.map (fun c => 2 * (ξ c).re)).sum) * (‖P.derivative.eval b‖ / r)) ^ 2) := by
    intro b ⟨hb_fr, hb_B⟩
    have hb_notU : b ∉ U := by rw [frontier, hU_open.interior_eq] at hb_fr; exact hb_fr.2
    have hb_norm : ‖P.eval b - A‖ = r := by
      have hle : ‖P.eval b - A‖ ≤ r := by
        have hcl : P.eval b ∈ closure (Metric.ball A r) :=
          closure_mono (Set.image_subset_iff.mpr (connectedComponentIn_subset _ _))
            (image_closure_subset_closure_image P.continuous ⟨b, hb_fr.1, rfl⟩)
        simpa [mem_closedBall, dist_eq_norm] using closure_ball_subset_closedBall hcl
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso
        -- If `‖P b - A‖ < r`, then `ball b ρ ⊆ P⁻¹' ball A r` meets `U`, forcing `b ∈ U`!
        obtain ⟨ρ, hρ, hbr⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage P.continuous) b
          (by simpa [mem_preimage, mem_ball, dist_eq_norm] using hlt)
        obtain ⟨y, hyU, hyb⟩ := Metric.mem_closure_iff.mp hb_fr.1 ρ hρ
        have heq_cc : U = connectedComponentIn (P.eval ⁻¹' Metric.ball A r) y := connectedComponentIn_eq hyU
        exact hb_notU (heq_cc ▸ (convex_ball b ρ).isPreconnected.subset_connectedComponentIn (by rw [mem_ball, dist_comm]; exact hyb) hbr (mem_ball_self hρ))
      · exact heq
    have hP'b_ne : P.derivative.eval b ≠ 0 := fun h0 => hreg b h0 hb_norm
    -- If `K = 0`, then `u ≡ 0` everywhere, so `h₂ := 0` works trivially!
    by_cases hK0 : K = 0
    · obtain ⟨δ₀, hδ₀, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_ball b hb_B
      refine ⟨δ₀, fun _ => 0, hδ₀, hball_sub, contDiffOn_const, rfl, fun z _ => by simp [u, hK0], fun _ _ _ => ?_⟩
      simp [hK0, gradSqReal, partialX, partialY]
    · -- Nonempty `K`: straighten `P⁻¹' ball A r` near `b` via local biholomorphism `φ_b(w) := P⁻¹(A + (P b - A) * exp (-w))`!
      set v_b : ℂ := P.eval b - A
      have hvb_norm : ‖v_b‖ = r := hb_norm
      have hvb_ne : v_b ≠ 0 := norm_ne_zero_iff.mp (by rw [hvb_norm]; exact hr.ne')
      have hsdP : HasStrictDerivAt (fun z => P.eval z) (P.derivative.eval b) b := P.hasStrictDerivAt b
      let hsfP := hsdP.hasStrictFDerivAt_equiv hP'b_ne
      let eP := hsfP.toOpenPartialHomeomorph (fun z => P.eval z)
      have hb_src : b ∈ eP.source := hsfP.mem_toOpenPartialHomeomorph_source
      have hPb_tgt : P.eval b ∈ eP.target := eP.map_source hb_src
      -- Pick `η > 0` so `w ↦ A + v_b * exp (-w)` maps `closedBall 0 η` into `eP.target` AND `eP.symm` maps into `ball z₀ R \ K`!
      have hmap_cont : ContinuousAt (fun w : ℂ => A + v_b * Complex.exp (-w)) 0 := by fun_prop
      have hmap_0 : A + v_b * Complex.exp (-(0 : ℂ)) = P.eval b := by simp [v_b]
      have hsymm_cont : ContinuousAt (fun w : ℂ => eP.symm (A + v_b * Complex.exp (-w))) 0 :=
        ContinuousAt.comp (f := fun w : ℂ => A + v_b * Complex.exp (-w)) (g := eP.symm)
          (by rw [hmap_0]; exact eP.continuousOn_symm.continuousAt (eP.open_target.mem_nhds hPb_tgt)) hmap_cont
      have hsymm_0 : eP.symm (A + v_b * Complex.exp (-(0 : ℂ))) = b := by rw [hmap_0]; exact eP.left_inv hb_src
      obtain ⟨r1, hr1, hbr1⟩ := Metric.isOpen_iff.mp eP.open_target (P.eval b) hPb_tgt
      obtain ⟨r2, hr2, hbr2⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter eP.open_source) b ⟨hb_B, hb_src⟩
      obtain ⟨η1, hη1, hη1_sub⟩ := Metric.continuousAt_iff.mp hmap_cont r1 hr1
      obtain ⟨η2, hη2, hη2_sub⟩ := Metric.continuousAt_iff.mp hsymm_cont r2 hr2
      set η : ℝ := min (min (η1 / 2) (η2 / 2)) (1 / 2)
      have hη_pos : 0 < η := lt_min (lt_min (half_pos hη1) (half_pos hη2)) (by norm_num)
      let loc : ℂ → ℂ := fun w => eP.symm (A + v_b * Complex.exp (-w))
      have hloc_maps_tgt : MapsTo (fun w : ℂ => A + v_b * Complex.exp (-w)) (Metric.closedBall 0 η) eP.target := fun w hw =>
        hbr1 (by
          rw [mem_ball, ← hmap_0]; exact hη1_sub (lt_of_le_of_lt (mem_closedBall.mp hw)
            (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hη1))))
      have hloc_maps_B : MapsTo loc (Metric.closedBall 0 η) (Metric.ball z₀ R ∩ eP.source) := fun w hw =>
        hbr2 (by
          rw [mem_ball, ← hsymm_0]; exact hη2_sub (lt_of_le_of_lt (mem_closedBall.mp hw)
            (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hη2))))
      have hloc_P : ∀ w ∈ Metric.closedBall (0 : ℂ) η, P.eval (loc w) = A + v_b * Complex.exp (-w) := fun w hw =>
        eP.right_inv (hloc_maps_tgt hw)
      have hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 η) := by
        intro w hw
        have hw_tgt : A + v_b * Complex.exp (-w) ∈ eP.target := hloc_maps_tgt (ball_subset_closedBall hw)
        have hu_src : loc w ∈ eP.source := eP.map_target hw_tgt
        have hP'u_ne : P.derivative.eval (loc w) ≠ 0 :=
          deriv_ne_zero_of_injOn eP.open_source P.differentiable.differentiableOn eP.injOn (loc w) hu_src |> fun h => by
            rwa [(P.hasDerivAt (loc w)).deriv] at h
        have hsdu : HasStrictDerivAt (fun z => P.eval z) (P.derivative.eval (loc w)) (loc w) := P.hasStrictDerivAt (loc w)
        let hsfu := hsdu.hasStrictFDerivAt_equiv hP'u_ne
        let eu := hsfu.toOpenPartialHomeomorph (fun z => P.eval z)
        have hev : eP.symm =ᶠ[𝓝 (A + v_b * Complex.exp (-w))] eu.symm := by
          have hc := eP.continuousOn_symm.continuousAt (eP.open_target.mem_nhds hw_tgt)
          filter_upwards [eu.open_target.mem_nhds (by rw [← hloc_P w (ball_subset_closedBall hw)]; exact eu.map_source hsfu.mem_toOpenPartialHomeomorph_source),
            eP.open_target.mem_nhds hw_tgt,
            hc.tendsto.eventually (eu.open_source.mem_nhds hsfu.mem_toOpenPartialHomeomorph_source)] with v hv_eu hv_eP hv_src
          exact eu.injOn hv_src (eu.map_target hv_eu) ((eP.right_inv hv_eP).trans (eu.right_inv hv_eu).symm)
        have hsymm_d : DifferentiableAt ℂ eP.symm (A + v_b * Complex.exp (-w)) := by
          have h1 := hsdu.to_localInverse hP'u_ne
          rw [hloc_P w (ball_subset_closedBall hw)] at h1
          exact (h1.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt
        have hmap_d : DifferentiableAt ℂ (fun x : ℂ => A + v_b * Complex.exp (-x)) w :=
          (differentiableAt_const A).add ((differentiableAt_const v_b).mul (differentiableAt_id.neg.cexp))
        exact (hsymm_d.comp w hmap_d).differentiableWithinAt
      -- Key: `loc` maps `closedBall 0 η ∩ {Re w > 0}` into `U` and `closedBall 0 η ∩ {Re w ≤ 0}` outside `U`!
      have hloc_in_U : ∀ w ∈ Metric.closedBall (0 : ℂ) η, 0 < w.re → loc w ∈ U := by
        -- First show `loc '' (ball 0 η ∩ {Re w > 0})` meets `U` (since `b ∈ closure U` and `loc '' ball 0 η` is a nbhd of `b`)!
        have hloc_open : IsOpen (loc '' Metric.ball 0 η) := by
          have hloc_inj : InjOn loc (Metric.ball 0 η) := fun w₁ hw₁ w₂ hw₂ heq => by
            have h1 := congrArg P.eval heq
            rw [hloc_P w₁ (ball_subset_closedBall hw₁), hloc_P w₂ (ball_subset_closedBall hw₂)] at h1
            have h2 : Complex.exp (-w₁) = Complex.exp (-w₂) := mul_left_cancel₀ hvb_ne (add_left_cancel h1)
            have h3 : Complex.exp (w₂ - w₁) = 1 := by
              rw [show w₂ - w₁ = -w₁ + w₂ by ring, Complex.exp_add, h2, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
            obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h3
            have hnorm_diff : ‖w₂ - w₁‖ < 1 := by
              have hlt1 : ‖w₁‖ < 1 / 2 := lt_of_lt_of_le (mem_ball_zero_iff.mp hw₁) (min_le_right _ _)
              have hlt2 : ‖w₂‖ < 1 / 2 := lt_of_lt_of_le (mem_ball_zero_iff.mp hw₂) (min_le_right _ _)
              calc ‖w₂ - w₁‖ ≤ ‖w₂‖ + ‖w₁‖ := norm_sub_le _ _
                _ < 1 := by linarith
            rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hnorm_diff
            have hk0 : k = 0 := by
              by_contra hne
              have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
              have hpi := Real.pi_gt_three
              nlinarith
            rw [hk0] at hk; simp at hk
            exact (sub_eq_zero.mp hk).symm
          rw [Metric.isOpen_iff]; rintro _ ⟨w, hw, rfl⟩
          obtain ⟨r', hr', hb'⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
          have hd_ne := deriv_ne_zero_of_injOn isOpen_ball hloc_diff hloc_inj w hw
          exact ⟨r' * ‖deriv loc w‖ / 4, by positivity,
            (koebe_quarter_general hr' (hloc_diff.mono hb') (hloc_inj.mono hb')).trans (image_mono hb')⟩
        obtain ⟨ρ_b, hρb, hbr_b⟩ := Metric.isOpen_iff.mp hloc_open b ⟨0, mem_ball_self hη_pos, hsymm_0⟩
        obtain ⟨y, hyU, hy_dist⟩ := Metric.mem_closure_iff.mp hb_fr.1 ρ_b hρb
        obtain ⟨w_y, hwy_B, hloc_wy⟩ := hbr_b (by rw [mem_ball, dist_comm]; exact hy_dist)
        have hwy_re : 0 < w_y.re := by
          have hPy : ‖P.eval y - A‖ < r := by simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset (P.eval ⁻¹' Metric.ball A r) p₀ hyU
          rw [← hloc_wy, hloc_P w_y (ball_subset_closedBall hwy_B), add_sub_cancel_left, norm_mul, hvb_norm,
            Complex.norm_exp, Complex.neg_re] at hPy
          have hlt1 : Real.exp (-w_y.re) < 1 := by nlinarith
          linarith [Real.exp_lt_one_iff.mp hlt1]
        have hhalf_pre : loc '' (Metric.closedBall 0 η ∩ {w : ℂ | 0 < w.re}) ⊆ P.eval ⁻¹' Metric.ball A r := by
          rintro _ ⟨w, ⟨hwcb, hwre⟩, rfl⟩
          rw [mem_preimage, mem_ball, dist_eq_norm]
          rw [hloc_P w hwcb, add_sub_cancel_left, norm_mul, hvb_norm, Complex.norm_exp, Complex.neg_re]
          have hlt1 : Real.exp (-w.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith [show 0 < w.re from hwre])
          nlinarith
        have hhalf_conn : IsPreconnected (loc '' (Metric.closedBall 0 η ∩ {w : ℂ | 0 < w.re})) :=
          ((convex_closedBall (0 : ℂ) η).inter (convex_halfSpace_re_gt 0)).isPreconnected.image loc
            ((eP.continuousOn_symm.comp (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp continuous_neg))).continuousOn
              hloc_maps_tgt).mono Set.inter_subset_left)
        have heq_cc : U = connectedComponentIn (P.eval ⁻¹' Metric.ball A r) y := connectedComponentIn_eq hyU
        intro w hw hre
        rw [heq_cc]
        exact hhalf_conn.subset_connectedComponentIn ⟨w_y, ⟨ball_subset_closedBall hwy_B, hwy_re⟩, hloc_wy⟩ hhalf_pre ⟨w, ⟨hw, hre⟩, rfl⟩
      have hloc_out_U : ∀ w ∈ Metric.closedBall (0 : ℂ) η, w.re ≤ 0 → loc w ∉ U := fun w hw hre hmem => by
        have hlt : ‖P.eval (loc w) - A‖ < r := by simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset (P.eval ⁻¹' Metric.ball A r) p₀ hmem
        rw [hloc_P w hw, add_sub_cancel_left, norm_mul, hvb_norm, Complex.norm_exp, Complex.neg_re] at hlt
        have hge1 : 1 ≤ Real.exp (-w.re) := Real.one_le_exp (by linarith)
        nlinarith
      -- `h(w) := u (loc w)` on `closedBall 0 η ∩ {Re w ≥ 0}` is harmonic on `{Re w > 0}`, `> 0` on `{Re w > 0}`,
      -- `= 0` on `Re w = 0`, and continuous on `closedBall 0 η ∩ {Re w ≥ 0}`!
      -- Wait: why does `u (loc w) → 0` as `w → i y` (`|y| ≤ η`, `Re w > 0`)?
      -- Because `loc (i y) ∉ U`, while `ξ : U ≃ rightHalfPlane` is proper, so `‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖ → 1`!
      have hbdry_zero : ∀ y : ℝ, |y| ≤ η →
          Tendsto (fun w => u (loc w)) (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] ((y : ℂ) * Complex.I)) (𝓝 0) := by
        intro y hy
        have hy_cb : (y : ℂ) * Complex.I ∈ Metric.closedBall (0 : ℂ) η := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
        -- Show each term `-log ‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖ → 0`!
        have hterm0 : ∀ c ∈ K,
            Tendsto (fun w => -Real.log ‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖)
              (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] ((y : ℂ) * Complex.I)) (𝓝 0) := by
          intro c hc
          have hcU : c ∈ U := hK_sub c hc
          -- Equivalently, `‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖ → 1`!
          suffices Tendsto (fun w => ‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖)
              (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] ((y : ℂ) * Complex.I)) (𝓝 1) by
            simpa [Function.comp_def, Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp this).neg
          rw [Metric.tendsto_nhds]; intro ε hε; by_contra hnot; rw [Filter.not_eventually] at hnot
          have hex : ∀ n : ℕ, ∃ w ∈ Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re},
              dist w ((y : ℂ) * Complex.I) < 1 / ((n : ℝ) + 1) ∧
              ε ≤ |‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖ - 1| := fun n => by
            obtain ⟨w, ⟨hw1, hw2⟩, hbad⟩ := Filter.frequently_iff.mp hnot
              (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ((y : ℂ) * Complex.I) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
            push_neg at hbad
            exact ⟨w, hw1, by simpa [mem_ball] using hw2, by simpa [Real.dist_eq] using hbad⟩
          choose w hw_dom hw_dist hw_bad using hex
          -- Map `ξ (loc (w n))` into `𝔻` via Cayley `ζ_n := (ξ (loc (w n)) - ξ c) / (ξ (loc (w n)) + star (ξ c))`!
          let ζ : ℕ → ℂ := fun n => (ξ (loc (w n)) - ξ c) / (ξ (loc (w n)) + star (ξ c))
          have hζ_cb : ∀ n, ζ n ∈ Metric.closedBall (0 : ℂ) (1 - min ε (1 / 2)) := fun n => by
            have hlt1 : ‖ζ n‖ < 1 := by
              have h1 := hterm_pos (loc (w n)) (hloc_in_U _ (hw_dom n).1 (hw_dom n).2) c hc
                (fun hEq => hK_disj c hc (hEq ▸ (hloc_maps_B (hw_dom n).1).1))
              have hpos : 0 < ‖ζ n‖ := norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr fun h0 =>
                hK_disj c hc ((hξ_bij.injOn (hloc_in_U _ (hw_dom n).1 (hw_dom n).2) hcU h0) ▸ (hloc_maps_B (hw_dom n).1).1))
                (fun h0 => by have := congrArg Complex.re h0; simp at this; linarith [show 0 < (ξ (loc (w n))).re from hξ_bij.mapsTo (hloc_in_U _ (hw_dom n).1 (hw_dom n).2), show 0 < (ξ c).re from hξ_bij.mapsTo hcU]))
              exact (Real.log_neg_iff hpos).mp (by linarith)
            have hge := hw_bad n; rw [abs_of_neg (by linarith)] at hge
            rw [mem_closedBall_zero_iff]; linarith [min_le_left ε (1 / 2)]
          obtain ⟨ζ₀, hζ₀_cb, τ, hτ, hζ_lim⟩ := (isCompact_closedBall (0 : ℂ) (1 - min ε (1 / 2))).tendsto_subseq hζ_cb
          have hζ₀_lt1 : ‖ζ₀‖ < 1 := by have := mem_closedBall_zero_iff.mp hζ₀_cb; linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)]
          -- Invert Cayley: `W₀ := (ξ c + ζ₀ * star (ξ c)) / (1 - ζ₀) ∈ rightHalfPlane`, and `ξ (loc (w (τ n))) → W₀`!
          have h1mζ₀ : 1 - ζ₀ ≠ 0 := fun h0 => by rw [(sub_eq_zero.mp h0).symm, norm_one] at hζ₀_lt1; exact lt_irrefl 1 hζ₀_lt1
          set W₀ : ℂ := (ξ c + ζ₀ * star (ξ c)) / (1 - ζ₀)
          have hW₀_rhp : W₀ ∈ rightHalfPlane := by
            change 0 < W₀.re
            have hrew : W₀ =
                ((ξ c).re : ℂ) * ((1 + ζ₀) / (1 - ζ₀)) + ((ξ c).im : ℂ) * Complex.I := by
              dsimp [W₀]; field_simp [h1mζ₀]
              apply Complex.ext <;> simp [Complex.star_def] <;> ring
            rw [hrew, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
              cayley_poisson_re_eq (by simp : ‖(1 : ℂ)‖ = 1) h1mζ₀]
            have hnum : 0 < 1 - ‖ζ₀‖ ^ 2 := by nlinarith [norm_nonneg ζ₀]
            have hre_c : 0 < (ξ c).re := hξ_bij.mapsTo hcU
            have hden : 0 < ‖1 - ζ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1mζ₀)
            positivity
          obtain ⟨z_lim, hz_lim_U, hξ_zlim⟩ := hξ_bij.surjOn hW₀_rhp
          -- Continuity of `ξ⁻¹` at `W₀`: `loc (w (τ n)) → z_lim ∈ U`, contradicting `loc (w (τ n)) → loc (i y) ∉ U`!
          have hdξ_ne : deriv ξ z_lim ≠ 0 := deriv_ne_zero_of_injOn hU_open hξ_diff hξ_bij.injOn z_lim hz_lim_U
          have hsdξ : HasStrictDerivAt ξ (deriv ξ z_lim) z_lim := (hξ_diff.analyticAt (hU_open.mem_nhds hz_lim_U)).hasStrictDerivAt
          let hsfξ := hsdξ.hasStrictFDerivAt_equiv hdξ_ne
          let eξ := hsfξ.toOpenPartialHomeomorph ξ
          have hz_src : z_lim ∈ eξ.source := hsfξ.mem_toOpenPartialHomeomorph_source
          have hW₀_tgt : W₀ ∈ eξ.target := hξ_zlim ▸ eξ.map_source hz_src
          have hξw_lim : Tendsto (fun n => ξ (loc (w (τ n)))) atTop (𝓝 W₀) := by
            have hinv_lim : Tendsto (fun n => (ξ c + ζ (τ n) * star (ξ c)) / (1 - ζ (τ n))) atTop (𝓝 W₀) :=
              (tendsto_const_nhds.add (hζ_lim.mul tendsto_const_nhds)).div (tendsto_const_nhds.sub hζ_lim) h1mζ₀
            refine hinv_lim.congr fun n => ?_
            have hden_ne : ξ (loc (w (τ n))) + star (ξ c) ≠ 0 := fun h0 => by
              have := congrArg Complex.re h0; simp at this
              linarith [show 0 < (ξ (loc (w (τ n)))).re from hξ_bij.mapsTo (hloc_in_U _ (hw_dom (τ n)).1 (hw_dom (τ n)).2),
                show 0 < (ξ c).re from hξ_bij.mapsTo hcU]
            have h1m_ne : 1 - ζ (τ n) ≠ 0 := fun h0 => by
              have : ζ (τ n) = 1 := (sub_eq_zero.mp h0).symm
              have h1 := mem_closedBall_zero_iff.mp (hζ_cb (τ n))
              rw [this, norm_one] at h1; linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)]
            dsimp [ζ] at h1m_ne ⊢
            rw [div_eq_iff h1m_ne]
            have hden_ne' : ξ (loc (w (τ n))) + (starRingEnd ℂ) (ξ c) ≠ 0 := hden_ne
            field_simp [hden_ne']; ring
          have hloc_to_zlim : Tendsto (fun n => loc (w (τ n))) atTop (𝓝 z_lim) := by
            have h1 := (eξ.continuousOn_symm.continuousAt (eξ.open_target.mem_nhds hW₀_tgt)).tendsto.comp hξw_lim
            have hleft : eξ.symm W₀ = z_lim := by rw [← hξ_zlim]; exact eξ.left_inv hz_src
            rw [hleft] at h1
            -- Show `eξ.symm (ξ (loc (w (τ n)))) = loc (w (τ n))` eventually (`eξ.symm '' ball W₀ ρ ⊆ U` and `ξ` is injective on `U`)!
            have hev_U : ∀ᶠ n in atTop, eξ.symm (ξ (loc (w (τ n)))) ∈ U :=
              h1.eventually (hU_open.mem_nhds hz_lim_U)
            refine h1.congr' ?_
            filter_upwards [hξw_lim.eventually (eξ.open_target.mem_nhds hW₀_tgt), hev_U] with n hn_tgt hn_U
            exact hξ_bij.injOn hn_U (hloc_in_U _ (hw_dom (τ n)).1 (hw_dom (τ n)).2) (eξ.right_inv hn_tgt)
          have hw_lim : Tendsto (fun n => w (τ n)) atTop (𝓝 ((y : ℂ) * Complex.I)) := by
            rw [Metric.tendsto_atTop]; intro ρ hρ
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hρ
            exact ⟨N, fun n hn => (hw_dist (τ n)).trans (lt_of_le_of_lt
              (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_trans hn (hτ.id_le n)) 1)) hN)⟩
          have hloc_to_iy : Tendsto (fun n => loc (w (τ n))) atTop (𝓝 (loc ((y : ℂ) * Complex.I))) := by
            have h_inner : ContinuousAt (fun w : ℂ => A + v_b * Complex.exp (-w)) ((y : ℂ) * Complex.I) := by fun_prop
            exact (ContinuousAt.comp (f := fun w : ℂ => A + v_b * Complex.exp (-w)) (g := eP.symm)
              (eP.continuousOn_symm.continuousAt (eP.open_target.mem_nhds (hloc_maps_tgt hy_cb))) h_inner).tendsto.comp hw_lim
          have heq_z : loc ((y : ℂ) * Complex.I) = z_lim := tendsto_nhds_unique hloc_to_iy hloc_to_zlim
          exact hloc_out_U ((y : ℂ) * Complex.I) hy_cb (by simp) (heq_z ▸ hz_lim_U)
        -- Sum over `K`!
        obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
        have hsum0 : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
            Tendsto (fun w => (l.map (fun c => -Real.log ‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖)).sum)
              (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] ((y : ℂ) * Complex.I)) (𝓝 0) := by
          intro l hl
          induction l with
          | nil => simp [tendsto_const_nhds]
          | cons c cs ih =>
            simpa using (hterm0 c (hl c List.mem_cons_self)).add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc')))
        have htot := hsum0 lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)
        refine htot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        dsimp [u]; rw [if_pos (hloc_in_U w hw.1 hw.2), ← hlK]; rfl
      -- Apply `odd_reflection_holomorphic_extension` to `h_loc(w) := u (loc w)` on `closedBall 0 η ∩ {Re w ≥ 0}`!
      let h_loc : ℂ → ℝ := fun w => if 0 < w.re then u (loc w) else 0
      have hh_harm : InnerProductSpace.HarmonicOnNhd h_loc (Metric.ball 0 η ∩ {w : ℂ | 0 < w.re}) := by
        intro w hw
        have hopen : IsOpen (Metric.ball (0 : ℂ) η ∩ {x : ℂ | 0 < x.re}) := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
        have hev : h_loc =ᶠ[𝓝 w] fun x => (K.map (fun c => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)).sum :=
          Filter.eventually_of_mem (hopen.mem_nhds hw) (fun x hx => by
            have hxre : 0 < x.re := hx.2
            dsimp [h_loc, u]; rw [if_pos hxre, if_pos (hloc_in_U x (ball_subset_closedBall hx.1) hxre)])
        obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
        have hsum_harm : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
            InnerProductSpace.HarmonicAt (fun x => (l.map (fun c => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)).sum) w := by
          intro l hl
          induction l with
          | nil => simpa using (InnerProductSpace.harmonicAt_const (c := (0 : ℝ)) (x := w))
          | cons c cs ih =>
            have hcK := hl c List.mem_cons_self
            have hcU : c ∈ U := hK_sub c hcK
            have hφ_an : AnalyticAt ℂ (fun x => (ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))) w := by
              have hξl : AnalyticAt ℂ (fun x => ξ (loc x)) w :=
                (hξ_diff.analyticAt (hU_open.mem_nhds (hloc_in_U w (ball_subset_closedBall hw.1) hw.2))).comp
                  (hloc_diff.analyticAt (isOpen_ball.mem_nhds hw.1))
              refine (hξl.sub analyticAt_const).div (hξl.add analyticAt_const) (fun h0 => by
                have := congrArg Complex.re h0; simp at this
                linarith [show 0 < (ξ (loc w)).re from hξ_bij.mapsTo (hloc_in_U w (ball_subset_closedBall hw.1) hw.2),
                  show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
            have hφ_nz : (ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c)) ≠ 0 :=
              div_ne_zero (sub_ne_zero.mpr fun h0 =>
                hK_disj c hcK ((hξ_bij.injOn (hloc_in_U w (ball_subset_closedBall hw.1) hw.2) hcU h0) ▸ (hloc_maps_B (ball_subset_closedBall hw.1)).1))
                (fun h0 => by
                  have := congrArg Complex.re h0; simp at this
                  linarith [show 0 < (ξ (loc w)).re from hξ_bij.mapsTo (hloc_in_U w (ball_subset_closedBall hw.1) hw.2),
                    show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
            have h1 := (hφ_an.harmonicAt_log_norm hφ_nz).neg
            convert h1.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))) using 1; ext x; simp
        have h1 := hsum_harm lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)
        exact (InnerProductSpace.harmonicAt_congr_nhds (hev.mono fun x hx => by rw [hx, ← hlK]; rfl)).mpr h1
      have hh_cont : ContinuousOn h_loc (Metric.closedBall 0 η ∩ {w : ℂ | 0 ≤ w.re}) := by
        intro w hw
        rcases eq_or_lt_of_le (show 0 ≤ w.re from hw.2) with hre0 | hre_pos
        · have hw_im : w = ((w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [← hre0]
          have hy_le : |w.im| ≤ η := (Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.mp hw.1)
          have hlim := hbdry_zero w.im hy_le
          rw [← hw_im] at hlim
          have hhw : h_loc w = 0 := by dsimp [h_loc]; rw [if_neg (by linarith)]
          rw [ContinuousWithinAt, hhw, Metric.tendsto_nhds]; intro ε hε
          obtain ⟨r', hr', hb'⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim ε hε)
          rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]; refine ⟨r', hr', fun x ⟨hx_r, hx_dom⟩ => ?_⟩
          by_cases hxre : 0 < x.re
          · simpa [h_loc, if_pos hxre] using hb' ⟨hx_r, hx_dom.1, hxre⟩
          · simp [h_loc, if_neg hxre, hε]
        · have hloc_c : ContinuousAt loc w := by
            have h_in : ContinuousAt (fun x : ℂ => A + v_b * Complex.exp (-x)) w := by fun_prop
            exact ContinuousAt.comp (f := fun x : ℂ => A + v_b * Complex.exp (-x)) (g := eP.symm)
              (eP.continuousOn_symm.continuousAt (eP.open_target.mem_nhds (hloc_maps_tgt hw.1))) h_in
          have hev : h_loc =ᶠ[𝓝 w] fun x => (K.map (fun c => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)).sum := by
            filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre_pos,
              hloc_c.tendsto.eventually (hU_open.mem_nhds (hloc_in_U w hw.1 hre_pos))] with x hxre hxU
            have hxU' : loc x ∈ U := hxU
            dsimp [h_loc, u]; rw [if_pos hxre, if_pos hxU']
          obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
          have hsum_c : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
              ContinuousAt (fun x => (l.map (fun c => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)).sum) w := by
            intro l hl
            induction l with
            | nil => simp [continuousAt_const]
            | cons c cs ih =>
              have hcK := hl c List.mem_cons_self
              have hcU : c ∈ U := hK_sub c hcK
              have hξ_c : ContinuousAt (fun x => ξ (loc x)) w :=
                (hξ_diff.continuousOn.continuousAt (hU_open.mem_nhds (hloc_in_U w hw.1 hre_pos))).comp hloc_c
              have hφ_c : ContinuousAt (fun x => (ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))) w :=
                (hξ_c.sub continuousAt_const).div (hξ_c.add continuousAt_const) (fun h0 => by
                  have := congrArg Complex.re h0; simp at this
                  linarith [show 0 < (ξ (loc w)).re from hξ_bij.mapsTo (hloc_in_U w hw.1 hre_pos), show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
              have hφ_nz : (ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c)) ≠ 0 :=
                div_ne_zero (sub_ne_zero.mpr fun h0 =>
                  hK_disj c hcK ((hξ_bij.injOn (hloc_in_U w hw.1 hre_pos) hcU h0) ▸ (hloc_maps_B hw.1).1))
                  (fun h0 => by
                    have := congrArg Complex.re h0; simp at this
                    linarith [show 0 < (ξ (loc w)).re from hξ_bij.mapsTo (hloc_in_U w hw.1 hre_pos), show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
              have h1 : ContinuousAt (fun x => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖) w :=
                (ContinuousAt.comp (g := Real.log)
                  (f := fun x => ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)
                  (Real.continuousAt_log (norm_ne_zero_iff.mpr hφ_nz)) hφ_c.norm).neg
              convert h1.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))) using 1; ext x; simp
          have hc_w := hsum_c lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)
          have hev' : (fun x => (lK.map (fun c => -Real.log ‖(ξ (loc x) - ξ c) / (ξ (loc x) + star (ξ c))‖)).sum) =ᶠ[𝓝 w] h_loc :=
            hev.mono fun x hx => by rw [hx, ← hlK]; rfl
          exact (hc_w.congr hev').continuousWithinAt
      have hh_pos : ∀ w ∈ Metric.closedBall (0 : ℂ) η, 0 < w.re → 0 < h_loc w := fun w hw hre => by
        dsimp [h_loc, u]; rw [if_pos hre, if_pos (hloc_in_U w hw hre)]
        obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hK0
        obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hc₀
        rw [hM', Multiset.map_cons, Multiset.sum_cons]
        have h1 := hterm_pos (loc w) (hloc_in_U w hw hre) c₀ hc₀ (fun hEq => hK_disj c₀ hc₀ (hEq ▸ (hloc_maps_B hw).1))
        have h2 : 0 ≤ (M'.map (fun c => -Real.log ‖(ξ (loc w) - ξ c) / (ξ (loc w) + star (ξ c))‖)).sum :=
          Multiset.sum_nonneg fun y hy => by
            rcases Multiset.mem_map.mp hy with ⟨c, hcM, rfl⟩
            exact (hterm_pos (loc w) (hloc_in_U w hw hre) c (by rw [hM']; exact Multiset.mem_cons_of_mem hcM)
              (fun hEq => hK_disj c (by rw [hM']; exact Multiset.mem_cons_of_mem hcM) (hEq ▸ (hloc_maps_B hw).1))).le
        exact add_pos_of_pos_of_nonneg h1 h2
      obtain ⟨F_ref, α_ref, hα_pos, hF_diff, hF0, hdF0, hF_re⟩ :=
        odd_reflection_holomorphic_extension hη_pos hh_harm hh_cont hh_pos (fun y _ => by dsimp [h_loc]; simp)
      -- Notice `F_ref` is odd-symmetric on `ball 0 η` (`(F_ref w).re < 0` on `{Re w < 0}`! Wait: `Re(F_ref w) = -Re(F_ref (-star w))`!).
      -- Check: `w ↦ F_ref w + star (F_ref (-star w))` is holomorphic on `ball 0 η` and vanishes on `iℝ` (where `Re F_ref = 0` → wait: we only need `Re(F_ref w) < 0` on `Re w < 0` near `0`!).
      -- Since `F_ref 0 = 0` and `deriv F_ref 0 = α_ref > 0`, near `0` `F_ref w = α_ref * w + O(w²)`!
      -- Even better: `F_ref` maps `ball 0 η` holomorphically, `Re(F_ref (i y)) = 0` (by `hh_cont` + `hF_re`), so by Schwarz reflection
      -- `G(w) := -star (F_ref (-star w))` is holomorphic on `ball 0 η` and agrees with `F_ref` on `iℝ` (wait: `Re G(i y) = -Re F_ref(i y) = 0 = Re F_ref(i y)` and `Im G(i y) = Im F_ref(i y)`!),
      -- so `F_ref (-star w) = -star (F_ref w)` EVERYWHERE on `ball 0 η`!
      -- Hence for `w ∈ ball 0 η` with `w.re < 0`: `(F_ref w).re = -(F_ref (-star w)).re = -h_loc (-star w) < 0`!!
      have hF_odd_re : ∀ w ∈ Metric.ball (0 : ℂ) η, w.re < 0 → (F_ref w).re < 0 := by
        let G : ℂ → ℂ := fun w => -star (F_ref (-star w))
        have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 η) := by
          intro w hw
          have hw' : -star w ∈ Metric.ball (0 : ℂ) η := by simpa [mem_ball_zero_iff] using hw
          have hFd := (hF_diff.differentiableAt (isOpen_ball.mem_nhds hw')).hasDerivAt
          have hGd : HasDerivAt G (star (deriv F_ref (-star w))) w := by
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hFd
            have hmap : Tendsto (fun t : ℂ => -star t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
              tendsto_nhdsWithin_iff.mpr ⟨by simpa [Function.comp_def] using (show Continuous (fun t : ℂ => -star t) by fun_prop).tendsto 0 |>.mono_left nhdsWithin_le_nhds,
                Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => neg_ne_zero.mpr (by simpa using ht)⟩
            have h2 := (Complex.conjCLE.continuous.tendsto _).comp (h1.comp hmap)
            refine h2.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            simp only [Function.comp_apply, slope_def_field, G, Complex.conjCLE_apply, star_def]
            have hsub : -star (w + t) = -star w + -star t := by simp; ring
            rw [show -(starRingEnd ℂ) (w + t) = -(starRingEnd ℂ) w + -(starRingEnd ℂ) t by simp; ring]
            have hconj_div : (starRingEnd ℂ) ((F_ref (-(starRingEnd ℂ) w + -(starRingEnd ℂ) t) - F_ref (-(starRingEnd ℂ) w)) / (-(starRingEnd ℂ) t)) =
                (-(starRingEnd ℂ) (F_ref (-(starRingEnd ℂ) w + -(starRingEnd ℂ) t)) - -(starRingEnd ℂ) (F_ref (-(starRingEnd ℂ) w))) / t := by
              rw [map_div₀, map_sub, map_neg, Complex.conj_conj]
              have ht_ne : t ≠ 0 := ht; field_simp [ht_ne]; ring
            simpa [div_eq_inv_mul] using hconj_div
          exact hGd.differentiableAt.differentiableWithinAt
        -- On `iℝ ∩ ball 0 η`, `F_ref w = G w`? Careful: `Re F_ref (i y) = 0`, so `G (i y) = -star (F_ref (i y)) = F_ref (i y)`!
        have hF_im_axis : ∀ y : ℝ, |y| < η → (F_ref ((y : ℂ) * Complex.I)).re = 0 := fun y hy => by
          have hy_B : (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
          have hline : Tendsto (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 ((y : ℂ) * Complex.I)) := by
            simpa using ((show Continuous (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
          have h1 : Tendsto (fun t : ℝ => (F_ref ((t : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] (0 : ℝ))
              (𝓝 (F_ref ((y : ℂ) * Complex.I)).re) :=
            (Complex.continuous_re.continuousAt.comp (hF_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hy_B))).tendsto.comp hline
          have h2 : Tendsto (fun t : ℝ => (F_ref ((t : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hmap : Tendsto (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
                (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] ((y : ℂ) * Complex.I)) := by
              rw [tendsto_nhdsWithin_iff]; refine ⟨hline, ?_⟩
              filter_upwards [Ioo_mem_nhdsGT (show 0 < η - |y| by linarith)] with t ht
              refine ⟨by rw [mem_closedBall_zero_iff]; exact (norm_add_le _ _).trans (by
                rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith [ht.2]),
                by simp [ht.1]⟩
            refine ((hbdry_zero y hy.le).comp hmap).congr' ?_
            filter_upwards [Ioo_mem_nhdsGT (show 0 < η - |y| by linarith)] with t ht
            have htB : (t : ℂ) + (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
              rw [mem_ball_zero_iff]; exact lt_of_le_of_lt (norm_add_le _ _) (by
                rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith [ht.2])
            have hre_pos : 0 < ((t : ℂ) + (y : ℂ) * Complex.I).re := by simp [ht.1]
            simp only [Function.comp_apply, hF_re _ htB hre_pos, h_loc, if_pos hre_pos]
          exact tendsto_nhds_unique h1 h2
        have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F_ref w = G w := by
          rw [Filter.frequently_iff]; intro S hS
          obtain ⟨r', hr', hb'⟩ := Metric.mem_nhdsWithin_iff.mp hS
          let y : ℝ := min (r' / 2) (η / 2)
          have hy0 : 0 < y := lt_min (half_pos hr') (half_pos hη_pos)
          have hy_lt : |y| < η := by rw [abs_of_pos hy0]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
          refine ⟨(y : ℂ) * Complex.I, hb' ⟨by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le, Complex.norm_I, mul_one]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr'),
            mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne') Complex.I_ne_zero⟩, ?_⟩
          have hneg : -(starRingEnd ℂ) ((y : ℂ) * Complex.I) = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp
          dsimp [G]; rw [hneg]
          apply Complex.ext
          · simp [hF_im_axis y hy_lt]
          · simp
        have hEq := (hF_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
          (hG_diff.analyticOnNhd isOpen_ball) (convex_ball 0 η).isPreconnected (mem_ball_self hη_pos) hfreq
        intro w hw hre
        have h1 := congrArg Complex.re (hEq hw)
        dsimp [G] at h1
        have hw' : -star w ∈ Metric.ball (0 : ℂ) η := by simpa [mem_ball_zero_iff] using hw
        have hre' : 0 < (-star w).re := by simp [hre]
        have h2 := hF_re _ hw' hre'
        have h3 := hh_pos (-star w) (ball_subset_closedBall hw') hre'
        simp only [Complex.star_def] at h2 h3
        rw [h1, h2]; linarith
      -- Pull `F_ref` back to `z`-plane via `w(z) := -log((P z - A) / v_b)` on a small ball `ball b δ₀`!
      obtain ⟨δ₁, hδ₁, hball_sub_R⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter eP.open_source) b ⟨hb_B, hb_src⟩
      -- Map `z ↦ (P z - A) / v_b` sends `b ↦ 1`, so pick `δ₂ > 0` where `‖(P z - A) / v_b - 1‖ < 1 / 2` and `‖-Complex.log ((P z - A) / v_b)‖ < η`!
      have hratio_c : ContinuousAt (fun z : ℂ => -Complex.log ((P.eval z - A) / v_b)) b := by
        have h1 : ContinuousAt (fun z : ℂ => (P.eval z - A) / v_b) b :=
          (P.continuous.continuousAt.sub continuousAt_const).div_const v_b
        have h1b : (P.eval b - A) / v_b = 1 := div_self hvb_ne
        exact (Complex.hasDerivAt_log (by rw [h1b]; simp)).continuousAt.comp h1 |>.neg
      have hratio_0 : -Complex.log ((P.eval b - A) / v_b) = 0 := by rw [div_self hvb_ne, Complex.log_one, neg_zero]
      obtain ⟨δ₂, hδ₂, hball_η⟩ := Metric.continuousAt_iff.mp hratio_c η hη_pos
      have hslit_c : ContinuousAt (fun z : ℂ => (P.eval z - A) / v_b) b :=
        (P.continuous.continuousAt.sub continuousAt_const).div_const v_b
      obtain ⟨δ₃, hδ₃, hball_slit⟩ := Metric.continuousAt_iff.mp hslit_c (1 / 2) (by norm_num)
      set δ₀ : ℝ := min (min δ₁ δ₂) δ₃
      have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₁ hδ₂) hδ₃
      let wOf : ℂ → ℂ := fun z => -Complex.log ((P.eval z - A) / v_b)
      have hwOf_maps : MapsTo wOf (Metric.ball b δ₀) (Metric.ball 0 η) := fun z hz => by
        rw [mem_ball_zero_iff, ← dist_zero_right, ← hratio_0]
        exact hball_η (lt_of_lt_of_le (mem_ball.mp hz) ((min_le_left _ _).trans (min_le_right _ _)))
      have hwOf_diff : DifferentiableOn ℂ wOf (Metric.ball b δ₀) := fun z hz => by
        have h1 : ‖(P.eval z - A) / v_b - 1‖ < 1 / 2 := by
          have := hball_slit (lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _))
          rwa [div_self hvb_ne, dist_eq_norm] at this
        have hre_pos : 0 < ((P.eval z - A) / v_b).re := by
          have habs := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) h1)).1
          simp only [Complex.sub_re, Complex.one_re] at habs; linarith
        have hlog_d : DifferentiableAt ℂ Complex.log ((P.eval z - A) / v_b) :=
          (Complex.hasDerivAt_log (Or.inl hre_pos)).differentiableAt
        exact (hlog_d.comp z (((P.differentiableAt (x := z)).sub (differentiableAt_const A)).div_const v_b)).neg.differentiableWithinAt
      have hloc_wOf : ∀ z ∈ Metric.ball b δ₀, loc (wOf z) = z := fun z hz => by
        have hz_src : z ∈ eP.source := (hball_sub_R (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)).2
        have hwB : wOf z ∈ Metric.ball (0 : ℂ) η := hwOf_maps hz
        have hloc_src : loc (wOf z) ∈ eP.source := (hloc_maps_B (ball_subset_closedBall hwB)).2
        have h1 : ‖(P.eval z - A) / v_b - 1‖ < 1 / 2 := by
          have := hball_slit (lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _))
          rwa [div_self hvb_ne, dist_eq_norm] at this
        have hnz : (P.eval z - A) / v_b ≠ 0 := fun h0 => by rw [h0, zero_sub, norm_neg, norm_one] at h1; linarith
        have hPeq : P.eval (loc (wOf z)) = P.eval z := by
          rw [hloc_P _ (ball_subset_closedBall hwB)]; dsimp [wOf]; rw [neg_neg, Complex.exp_log hnz, mul_div_cancel₀ _ hvb_ne, add_sub_cancel]
        exact eP.injOn hloc_src hz_src hPeq
      let H₂ : ℂ → ℂ := fun z => F_ref (wOf z)
      have hH₂_diff : DifferentiableOn ℂ H₂ (Metric.ball b δ₀) := hF_diff.comp hwOf_diff hwOf_maps
      let h₂ : ℂ → ℝ := fun z => (H₂ z).re
      refine ⟨δ₀, h₂, hδ₀, (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans (hball_sub_R.trans Set.inter_subset_left),
        (re_holomorphic_grad_and_laplacian isOpen_ball hH₂_diff).1, by simp [h₂, H₂, wOf, hratio_0, hF0], fun z hz => ?_, ?_⟩
      · have hwB := hwOf_maps hz
        have hzw : z = loc (wOf z) := (hloc_wOf z hz).symm
        by_cases hre : 0 < (wOf z).re
        · have hzU : z ∈ U := hzw ▸ hloc_in_U _ (ball_subset_closedBall hwB) hre
          have hval : h₂ z = u z := by
            dsimp [h₂, H₂]; rw [hF_re _ hwB hre]; dsimp [h_loc]; rw [if_pos hre, ← hzw]
          rw [hval, max_eq_left (hu_nn z ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans (hball_sub_R.trans Set.inter_subset_left) hz))]
        · push_neg at hre
          have hz_notU : z ∉ U := hzw ▸ hloc_out_U _ (ball_subset_closedBall hwB) hre
          have hu0 : u z = 0 := by dsimp [u]; rw [if_neg hz_notU]
          have hh2_le0 : h₂ z ≤ 0 := by
            rcases lt_or_eq_of_le hre with hlt | heq
            · exact (hF_odd_re _ hwB hlt).le
            · have hw_im : wOf z = (((wOf z).im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [heq]
              -- On `iℝ ∩ ball 0 η`, `h₂ z = 0` (by `hF_re` continuity from `Re > 0`)!
              have hline_w : Tendsto (fun t : ℝ => (t : ℂ) + wOf z) (𝓝[>] (0 : ℝ)) (𝓝 (wOf z)) := by
                simpa using ((show Continuous (fun t : ℝ => (t : ℂ) + wOf z) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
              have hlim : Tendsto (fun t : ℝ => (F_ref ((t : ℂ) + wOf z)).re) (𝓝[>] (0 : ℝ)) (𝓝 (F_ref (wOf z)).re) :=
                (Complex.continuous_re.continuousAt.comp (hF_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hwB))).tendsto.comp hline_w
              have hlim0 : Tendsto (fun t : ℝ => (F_ref ((t : ℂ) + wOf z)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
                have hy_lt : |(wOf z).im| < η := by
                  have h1 := mem_ball_zero_iff.mp hwB; rw [hw_im, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at h1; exact h1
                have hmap : Tendsto (fun t : ℝ => (t : ℂ) + wOf z) (𝓝[>] (0 : ℝ))
                    (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] (((wOf z).im : ℝ) * Complex.I)) := by
                  rw [tendsto_nhdsWithin_iff]; refine ⟨by rwa [← hw_im], ?_⟩
                  filter_upwards [Ioo_mem_nhdsGT (show 0 < η - |(wOf z).im| by linarith)] with t ht
                  refine ⟨by rw [mem_closedBall_zero_iff, hw_im]; exact (norm_add_le _ _).trans (by
                    rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith [ht.2]),
                    by simp [heq, ht.1]⟩
                refine ((hbdry_zero (wOf z).im hy_lt.le).comp hmap).congr' ?_
                filter_upwards [Ioo_mem_nhdsGT (show 0 < η - |(wOf z).im| by linarith)] with t ht
                have htB : (t : ℂ) + wOf z ∈ Metric.ball (0 : ℂ) η := by
                  rw [mem_ball_zero_iff, hw_im]; exact lt_of_le_of_lt (norm_add_le _ _) (by
                    rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith [ht.2])
                have hre_p : 0 < ((t : ℂ) + wOf z).re := by simp [heq, ht.1]
                simp only [Function.comp_apply, hF_re _ htB hre_p, h_loc, if_pos hre_p]
              dsimp [h₂, H₂]; rw [tendsto_nhds_unique hlim hlim0]
          rw [hu0, max_eq_right hh2_le0]
      · -- Exact boundary gradient identity at `b`: `gradSqReal h₂ b = (∑ 2 (ξ c).re * ‖P'(b)‖ / r) ^ 2`!
        intro hA1 hPb_eq hξ_asymp
        have hgsq_H2 := ((re_holomorphic_grad_and_laplacian isOpen_ball hH₂_diff).2 b (mem_ball_self hδ₀)).2.2.1
        -- `deriv H₂ b = deriv F_ref 0 * deriv wOf b = α_ref * (-P'(b) / v_b)`!
        have hdwOf : HasDerivAt wOf (-P.derivative.eval b / v_b) b := by
          have h1 : HasDerivAt (fun z : ℂ => (P.eval z - A) / v_b) (P.derivative.eval b / v_b) b :=
            ((P.hasDerivAt b).sub_const A).div_const v_b
          have h2 : HasDerivAt Complex.log 1 ((P.eval b - A) / v_b) := by
            rw [div_self hvb_ne]; simpa using Complex.hasDerivAt_log (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))
          have h3 := (h2.comp b h1).neg
          change HasDerivAt (fun z => -Complex.log ((P.eval z - A) / v_b)) (-(1 * (P.derivative.eval b / v_b))) b at h3
          rw [one_mul, ← neg_div] at h3; exact h3
        have hH2_d : HasDerivAt H₂ ((α_ref : ℂ) * (-P.derivative.eval b / v_b)) b := by
          have hFd : HasDerivAt F_ref (α_ref : ℂ) 0 := by
            rw [← hdF0]; exact (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hη_pos))).hasDerivAt
          have hFd' : HasDerivAt F_ref (α_ref : ℂ) (wOf b) := by simpa [wOf, hratio_0] using hFd
          exact hFd'.comp b hdwOf
        -- Identify `α_ref = ∑_{c ∈ K} 2 * (ξ c).re` via `tendsto_rhp_green_div_t` along `t ↦ loc (t : ℂ)`!
        have hα_eq : α_ref = (K.map (fun c => 2 * (ξ c).re)).sum := by
          have hvb_eq : v_b = -(r : ℂ) * A := by dsimp [v_b]; rw [hPb_eq]; push_cast; ring
          have hW_rhp : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), 0 < (ξ (loc (t : ℂ))).re := by
            filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
            exact hξ_bij.mapsTo (hloc_in_U (t : ℂ) (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2.le) (by simp [ht.1]))
          have hW_asymp : Tendsto (fun t : ℝ => (t : ℂ) * ξ (loc (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
            have hloc_tend : Tendsto (fun t : ℝ => loc (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[U] b) := by
              rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
              · have hc : ContinuousAt (fun t : ℝ => loc (t : ℂ)) 0 :=
                  ContinuousAt.comp (f := fun t : ℝ => (t : ℂ)) (g := loc)
                    (hloc_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hη_pos)))
                    Complex.continuous_ofReal.continuousAt
                have hloc0 : loc 0 = b := hsymm_0
                have ht0 : Tendsto (fun t : ℝ => loc (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (loc 0)) :=
                  hc.tendsto.mono_left nhdsWithin_le_nhds
                rwa [hloc0] at ht0
              · filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
                exact hloc_in_U (t : ℂ) (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2.le) (by simp [ht.1])
            have hrat := hξ_asymp.comp hloc_tend
            have hlim_exp : Tendsto (fun t : ℝ => (t : ℂ) * (1 / (1 - Complex.exp (-(t : ℂ))) - (1 / 2 : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
              have hslope : Tendsto (fun t : ℝ => (1 - Complex.exp (-(t : ℂ))) / (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
                have hd_exp : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ))) (-1 : ℂ) 0 := by
                  have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ)) (-1 : ℂ) 0 := by
                    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
                    exact h0.neg
                  have h2 := (Complex.hasDerivAt_exp (-(0 : ℂ))).scomp (0 : ℝ) h1
                  change HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ))) ((-1 : ℂ) • Complex.exp (-(0 : ℂ))) 0 at h2
                  rw [neg_zero, Complex.exp_zero, smul_eq_mul, mul_one] at h2; exact h2
                have hd : HasDerivAt (fun t : ℝ => 1 - Complex.exp (-(t : ℂ))) (1 : ℂ) 0 := by
                  have h0 := hd_exp.const_sub (1 : ℂ); rw [neg_neg] at h0; exact h0
                have h2 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
                refine h2.congr' ?_
                filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field, div_eq_inv_mul, Complex.real_smul]
              have h1 := (hslope.inv₀ one_ne_zero).sub (by simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul (tendsto_const_nhds (x := (1 / 2 : ℂ))))
              rw [inv_one, sub_zero] at h1
              refine h1.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
              have h1me_ne : 1 - Complex.exp (-(t : ℂ)) ≠ 0 := fun h0 => by
                have hn := congrArg norm (sub_eq_zero.mp h0).symm
                rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one] at hn
                linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp ht))]
              field_simp [ht_ne, h1me_ne]
            have hdiv := hlim_exp.div hrat one_ne_zero
            rw [div_one] at hdiv
            refine hdiv.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
            have htcb : (t : ℂ) ∈ Metric.closedBall (0 : ℂ) η := by
              rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2.le
            have hsub_P : P.eval (loc (t : ℂ)) - P.eval b = (r : ℂ) * A * (1 - Complex.exp (-(t : ℂ))) := by
              rw [hloc_P (t : ℂ) htcb, hvb_eq, hPb_eq]; push_cast; ring
            have h1me_ne : 1 - Complex.exp (-(t : ℂ)) ≠ 0 := fun h0 => by
              have hn := congrArg norm (sub_eq_zero.mp h0).symm
              rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one] at hn
              linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)]
            have hrA_ne : (r : ℂ) * A ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (norm_ne_zero_iff.mp (by rw [hA1]; exact one_ne_zero))
            have hquot : ((r : ℂ) * A) / (P.eval (loc (t : ℂ)) - P.eval b) = 1 / (1 - Complex.exp (-(t : ℂ))) := by
              rw [hsub_P, div_mul_eq_div_div, div_self hrA_ne]
            have hξ_ne : ξ (loc (t : ℂ)) ≠ 0 := fun h0 => by
              have := hξ_bij.mapsTo (hloc_in_U (t : ℂ) htcb (by simp [ht.1])); rw [h0] at this
              exact lt_irrefl 0 (by simpa [rightHalfPlane] using this)
            have hfac_ne : (1 / (1 - Complex.exp (-(t : ℂ))) - (1 / 2 : ℂ)) ≠ 0 := fun h0 => by
              have h1 : 1 / (1 - Complex.exp (-(t : ℂ))) = (1 / 2 : ℂ) := sub_eq_zero.mp h0
              have h2 : 1 - Complex.exp (-(t : ℂ)) = 2 := by have := (div_eq_iff h1me_ne).mp h1; linear_combination -2 * this
              have h3 : Complex.exp (-(t : ℂ)) = -1 := by linear_combination -h2
              have h4 := congrArg Complex.re h3; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h4
              linarith [Real.exp_pos (-t)]
            change ((t : ℂ) * (1 / (1 - Complex.exp (-(t : ℂ))) - 1 / 2)) / ((((r : ℂ) * A) / (P.eval (loc (t : ℂ)) - P.eval b) - 1 / 2) / ξ (loc (t : ℂ))) =
              (t : ℂ) * ξ (loc (t : ℂ))
            rw [hquot, div_div_eq_mul_div, mul_assoc, mul_comm (1 / (1 - Complex.exp (-(t : ℂ))) - 1 / 2) (ξ (loc (t : ℂ))),
              ← mul_assoc, mul_div_cancel_right₀ _ hfac_ne]
          -- Compute `lim_{t ↓ 0} (F_ref t).re / t` in two ways: `= α_ref` and `= ∑ 2 (ξ c).re`!
          have hlim1 : Tendsto (fun t : ℝ => (F_ref (t : ℂ)).re / t) (𝓝[>] (0 : ℝ)) (𝓝 α_ref) := by
            have hd : HasDerivAt (fun t : ℝ => (F_ref (t : ℂ)).re) α_ref 0 := by
              have hFd : HasDerivAt F_ref (α_ref : ℂ) 0 := by
                rw [← hdF0]; exact (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hη_pos))).hasDerivAt
              simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hFd.comp_ofReal
            have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
            refine h1.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field, hF0, div_eq_inv_mul]
          obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
          have hsum_lim : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
              Tendsto (fun t : ℝ => (l.map (fun c => -Real.log ‖(ξ (loc (t : ℂ)) - ξ c) / (ξ (loc (t : ℂ)) + star (ξ c))‖)).sum / t)
                (𝓝[>] (0 : ℝ)) (𝓝 (l.map (fun c => 2 * (ξ c).re)).sum) := by
            intro l hl
            induction l with
            | nil => simp [tendsto_const_nhds]
            | cons c cs ih =>
              have h1 := tendsto_rhp_green_div_t (hξ_bij.mapsTo (hK_sub c (hl c List.mem_cons_self))) hW_rhp hW_asymp
              simpa [add_div] using h1.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc')))
          have hlim2 := hsum_lim lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)
          have hlim2' : Tendsto (fun t : ℝ => (F_ref (t : ℂ)).re / t) (𝓝[>] (0 : ℝ)) (𝓝 (K.map (fun c => 2 * (ξ c).re)).sum) := by
            rw [show (lK.map (fun c => 2 * (ξ c).re)).sum = (K.map (fun c => 2 * (ξ c).re)).sum by rw [← hlK]; rfl] at hlim2
            refine hlim2.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
            have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) η := by
              rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
            rw [hF_re (t : ℂ) htB (by simp [ht.1])]; dsimp [h_loc, u]
            rw [if_pos (by simp [ht.1]), if_pos (hloc_in_U (t : ℂ) (ball_subset_closedBall htB) (by simp [ht.1])), ← hlK]; rfl
          exact tendsto_nhds_unique hlim1 hlim2'
        rw [hgsq_H2, hH2_d.deriv, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
          hvb_norm, hα_eq]
  -- Step 3: Assemble `IsSubharmonicPhase u z₀ R`!
  refine ⟨?_, hbdry_ext⟩
  -- Continuity of `u` on `ball z₀ R`!
  have hu_cont : ContinuousOn u (Metric.ball z₀ R) := by
    intro z hz
    by_cases hzU : z ∈ U
    · have hev : u =ᶠ[𝓝 z] fun x => (K.map (fun c => -Real.log ‖(ξ x - ξ c) / (ξ x + star (ξ c))‖)).sum :=
        Filter.eventually_of_mem (hU_open.mem_nhds hzU) (fun x hx => by dsimp [u]; rw [if_pos hx])
      obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
      have hsc : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
          ContinuousAt (fun x => (l.map (fun c => -Real.log ‖(ξ x - ξ c) / (ξ x + star (ξ c))‖)).sum) z := by
        intro l hl
        induction l with
        | nil => simp [continuousAt_const]
        | cons c cs ih =>
          have hcK := hl c List.mem_cons_self
          have hcU := hK_sub c hcK
          have hξc := hξ_diff.continuousOn.continuousAt (hU_open.mem_nhds hzU)
          have hφc : ContinuousAt (fun x => (ξ x - ξ c) / (ξ x + star (ξ c))) z :=
            (hξc.sub continuousAt_const).div (hξc.add continuousAt_const) (fun h0 => by
              have := congrArg Complex.re h0; simp at this
              linarith [show 0 < (ξ z).re from hξ_bij.mapsTo hzU, show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
          have hφnz : (ξ z - ξ c) / (ξ z + star (ξ c)) ≠ 0 :=
            div_ne_zero (sub_ne_zero.mpr fun h0 => hK_disj c hcK ((hξ_bij.injOn hzU hcU h0) ▸ hz)) (fun h0 => by
              have := congrArg Complex.re h0; simp at this
              linarith [show 0 < (ξ z).re from hξ_bij.mapsTo hzU, show 0 < (ξ c).re from hξ_bij.mapsTo hcU])
          have hterm_c : ContinuousAt (fun x => -Real.log ‖(ξ x - ξ c) / (ξ x + star (ξ c))‖) z :=
            (ContinuousAt.comp (g := Real.log) (f := fun x => ‖(ξ x - ξ c) / (ξ x + star (ξ c))‖)
              (Real.continuousAt_log (norm_ne_zero_iff.mpr hφnz)) hφc.norm).neg
          convert hterm_c.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))) using 1; ext x; simp
      have hev' : (fun x => (lK.map (fun c => -Real.log ‖(ξ x - ξ c) / (ξ x + star (ξ c))‖)).sum) =ᶠ[𝓝 z] u :=
        hev.mono fun x hx => by rw [hx, ← hlK]; rfl
      exact ((hsc lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)).congr hev').continuousWithinAt
    · by_cases hzcl : z ∈ closure U
      · obtain ⟨δ₀, h₂, hδ₀, _, hcd, _, hmax, _⟩ := hbdry_ext z ⟨⟨hzcl, by rwa [hU_open.interior_eq]⟩, hz⟩
        have hc : ContinuousAt (fun x => max (h₂ x) 0) z :=
          ((hcd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀))).max continuousAt_const)
        have hev' : (fun x => max (h₂ x) 0) =ᶠ[𝓝 z] u :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ₀)) fun x hx => (hmax x hx).symm
        exact (hc.congr hev').continuousWithinAt
      · have hev : u =ᶠ[𝓝 z] fun _ => 0 :=
          Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hzcl) (fun x hx => by dsimp [u]; rw [if_neg (fun hU => hx (subset_closure hU))])
        exact ((continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℝ)) z).congr hev.symm).continuousWithinAt
  -- Open positivity set `{z ∈ ball z₀ R | 0 < u z}` equals `U ∩ ball z₀ R` when `K ≠ 0`, else `∅`!
  have hpos_sub_U : ∀ z ∈ Metric.ball z₀ R, 0 < u z → z ∈ U := fun z _ hpos => by
    by_contra hnot; dsimp [u] at hpos; rw [if_neg hnot] at hpos; exact lt_irrefl 0 hpos
  -- Local holomorphic representation of `u` on `U ∩ ball z₀ R`!
  have hloc_hol : ∀ z ∈ U ∩ Metric.ball z₀ R, ∃ ρ > 0, Metric.ball z ρ ⊆ U ∩ Metric.ball z₀ R ∧
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball z ρ) ∧ ∀ w ∈ Metric.ball z ρ, u w = (H w).re := by
    intro z ⟨hzU, hzB⟩
    obtain ⟨ρ, hρ, hbr⟩ := Metric.isOpen_iff.mp (hU_open.inter isOpen_ball) z ⟨hzU, hzB⟩
    have hex_c : ∀ c ∈ K, ∃ Lc : ℂ → ℂ, DifferentiableOn ℂ Lc (Metric.ball z ρ) ∧
        ∀ w ∈ Metric.ball z ρ, (Lc w).re = -Real.log ‖(ξ w - ξ c) / (ξ w + star (ξ c))‖ := by
      intro c hc
      have hcU := hK_sub c hc
      let φc : ℂ → ℂ := fun w => (ξ w - ξ c) / (ξ w + star (ξ c))
      have hden : ∀ w ∈ Metric.ball z ρ, ξ w + star (ξ c) ≠ 0 := fun w hw h0 => by
        have := congrArg Complex.re h0; simp at this
        linarith [show 0 < (ξ w).re from hξ_bij.mapsTo (hbr hw).1, show 0 < (ξ c).re from hξ_bij.mapsTo hcU]
      have hnz : ∀ w ∈ Metric.ball z ρ, φc w ≠ 0 := fun w hw =>
        div_ne_zero (sub_ne_zero.mpr fun h0 => hK_disj c hc ((hξ_bij.injOn (hbr hw).1 hcU h0) ▸ (hbr hw).2)) (hden w hw)
      have hφd : DifferentiableOn ℂ φc (Metric.ball z ρ) :=
        ((hξ_diff.mono (hbr.trans Set.inter_subset_left)).sub (differentiableOn_const _)).div
          ((hξ_diff.mono (hbr.trans Set.inter_subset_left)).add (differentiableOn_const _)) hden
      obtain ⟨L0, hL0d, _, hL0e⟩ := exists_holomorphic_log_on_ball hρ (mem_ball_self hρ) hφd hnz (Complex.exp_log (hnz z (mem_ball_self hρ)))
      refine ⟨fun w => -L0 w, hL0d.neg, fun w hw => ?_⟩
      have h1 := congrArg norm (hL0e w hw); rw [Complex.norm_exp] at h1; rw [Complex.neg_re, ← h1, Real.log_exp]
    obtain ⟨lK, hlK⟩ := Quotient.exists_rep K
    let L_of : ℂ → ℂ → ℂ := fun c w => if hc : c ∈ K then (hex_c c hc).choose w else 0
    refine ⟨ρ, hρ, hbr, fun w => (lK.map (fun c => L_of c w)).sum, ?_, fun w hw => ?_⟩
    · have hd : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) → DifferentiableOn ℂ (fun w => (l.map (fun c => L_of c w)).sum) (Metric.ball z ρ) := by
        intro l hl; induction l with
        | nil => simpa using differentiableOn_const (0 : ℂ)
        | cons c cs ih =>
          have hcK := hl c List.mem_cons_self
          have h1 : DifferentiableOn ℂ (L_of c) (Metric.ball z ρ) := by dsimp [L_of]; simp only [dif_pos hcK]; exact (hex_c c hcK).choose_spec.1
          have hsum_d : DifferentiableOn ℂ (fun w => L_of c w + (cs.map (fun c => L_of c w)).sum) (Metric.ball z ρ) :=
            h1.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc')))
          simpa only [List.map_cons, List.sum_cons] using hsum_d
      exact hd lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)
    · have hre : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K) →
          ((l.map (fun c => L_of c w)).sum).re = (l.map (fun c => -Real.log ‖(ξ w - ξ c) / (ξ w + star (ξ c))‖)).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons c cs ih =>
          have hcK := hl c List.mem_cons_self
          simp only [List.map_cons, List.sum_cons, Complex.add_re, ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))]
          congr 1; dsimp [L_of]; rw [dif_pos hcK]; exact (hex_c c hcK).choose_spec.2 w hw
      rw [hre lK (fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc)]
      dsimp [u]; rw [if_pos (hbr hw).1, ← hlK]; rfl
  refine
    { nonneg := hu_nn
      continuousOn := hu_cont
      grad_bounded := fun r' hr'0 hr'R => by
        -- Compactness of `closedBall z₀ r'`: every point `z` has a ball `ball z ρ_z` where `gradSqReal u` on `{u > 0}` is bounded!
        have hloc_bd : ∀ z ∈ Metric.closedBall z₀ r', ∃ ρ > 0, ∃ L : ℝ, 0 ≤ L ∧
            ∀ w ∈ Metric.ball z ρ, 0 < u w → gradSqReal u w ≤ L ^ 2 := by
          intro z hz
          have hzB : z ∈ Metric.ball z₀ R := closedBall_subset_ball hr'R hz
          by_cases hzU : z ∈ U
          · obtain ⟨ρ, hρ, _, H, hHd, hHre⟩ := hloc_hol z ⟨hzU, hzB⟩
            obtain ⟨L, hL⟩ := (isCompact_closedBall z (ρ / 2)).exists_bound_of_continuousOn
              ((hHd.analyticOnNhd isOpen_ball).deriv.continuousOn.mono (closedBall_subset_ball (half_lt_self hρ)))
            refine ⟨ρ / 2, half_pos hρ, max L 0, le_max_right _ _, fun w hw _ => ?_⟩
            have hev : u =ᶠ[𝓝 w] fun x => (H x).re :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.ball_subset_ball (half_lt_self hρ).le hw)) hHre
            have hgsq : gradSqReal u w = gradSqReal (fun x => (H x).re) w := by
              simp [gradSqReal, partialX, partialY, hev.fderiv_eq]
            rw [hgsq, ((re_holomorphic_grad_and_laplacian isOpen_ball hHd).2 w (Metric.ball_subset_ball (half_lt_self hρ).le hw)).2.2.1]
            exact pow_le_pow_left₀ (norm_nonneg _) ((hL w (ball_subset_closedBall hw)).trans (le_max_left L 0)) 2
          · by_cases hzcl : z ∈ closure U
            · obtain ⟨δ₀, h₂, hδ₀, _, hcd, _, hmax, _⟩ := hbdry_ext z ⟨⟨hzcl, by rwa [hU_open.interior_eq]⟩, hzB⟩
              have hcont_fd : ContinuousOn (fderiv ℝ h₂) (Metric.closedBall z (δ₀ / 2)) :=
                (hcd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono (closedBall_subset_ball (half_lt_self hδ₀))
              obtain ⟨L1, hL1⟩ := (isCompact_closedBall z (δ₀ / 2)).exists_bound_of_continuousOn
                (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hcont_fd))
              obtain ⟨L2, hL2⟩ := (isCompact_closedBall z (δ₀ / 2)).exists_bound_of_continuousOn
                (((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hcont_fd))
              let L : ℝ := max L1 0 + max L2 0
              refine ⟨δ₀ / 2, half_pos hδ₀, L, by dsimp [L]; positivity, fun w hw hwpos => ?_⟩
              have hw_b : w ∈ Metric.ball z δ₀ := Metric.ball_subset_ball (half_lt_self hδ₀).le hw
              have hh2_pos : 0 < h₂ w := by rw [hmax w hw_b] at hwpos; exact lt_max_iff.mp hwpos |>.resolve_right (lt_irrefl 0)
              have hopen_p : IsOpen (Metric.ball z δ₀ ∩ h₂ ⁻¹' Set.Ioi 0) :=
                hcd.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Ioi
              have hev : u =ᶠ[𝓝 w] h₂ := Filter.eventually_of_mem (hopen_p.mem_nhds ⟨hw_b, hh2_pos⟩)
                (fun x hx => by rw [hmax x hx.1, max_eq_left (Set.mem_Ioi.mp hx.2).le])
              have hgsq : gradSqReal u w = gradSqReal h₂ w := by simp [gradSqReal, partialX, partialY, hev.fderiv_eq]
              rw [hgsq]; unfold gradSqReal partialX partialY
              have h1 : |fderiv ℝ h₂ w 1| ≤ max L1 0 := (hL1 w (ball_subset_closedBall hw)).trans (le_max_left _ _)
              have h2 : |fderiv ℝ h₂ w Complex.I| ≤ max L2 0 := (hL2 w (ball_subset_closedBall hw)).trans (le_max_left _ _)
              have h1sq : (fderiv ℝ h₂ w 1) ^ 2 ≤ (max L1 0) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              have h2sq : (fderiv ℝ h₂ w Complex.I) ^ 2 ≤ (max L2 0) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
              dsimp [L]; nlinarith [le_max_right L1 0, le_max_right L2 0]
            · obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hzcl
              refine ⟨ρ, hρ, 0, le_rfl, fun w hw hwpos => ?_⟩
              have : w ∉ U := fun hU => hb hw (subset_closure hU)
              dsimp [u] at hwpos; rw [if_neg this] at hwpos; exact absurd hwpos (lt_irrefl 0)
        choose ρ_z hρz L_z hLz0 hLz using fun z : Metric.closedBall z₀ r' => hloc_bd z.1 z.2
        have hcov : Metric.closedBall z₀ r' ⊆ ⋃ z : Metric.closedBall z₀ r', Metric.ball z.1 (ρ_z z) :=
          fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hρz ⟨z, hz⟩)⟩
        obtain ⟨F, hF⟩ := (isCompact_closedBall z₀ r').elim_finite_subcover
          (fun z : Metric.closedBall z₀ r' => Metric.ball z.1 (ρ_z z)) (fun _ => isOpen_ball) hcov
        let L_max : ℝ := F.sup' (by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have := hF (mem_closedBall_self hr'0.le); simp [hempty] at this) L_z
        refine ⟨L_max, ?_, fun w hw hwpos => ?_⟩
        · obtain ⟨z, hzF⟩ := (by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have := hF (mem_closedBall_self hr'0.le); simp [hempty] at this : F.Nonempty)
          exact le_trans (hLz0 z) (Finset.le_sup' L_z hzF)
        · rcases mem_iUnion₂.mp (hF hw) with ⟨z, hzF, hwz⟩
          exact (hLz z w hwz hwpos).trans (pow_le_pow_left₀ (hLz0 z) (Finset.le_sup' L_z hzF) 2)
      contDiffOn_pos := by
        intro z ⟨hzB, hzpos⟩
        obtain ⟨ρ, hρ, hbr, H, hHd, hHre⟩ := hloc_hol z ⟨hpos_sub_U z hzB hzpos, hzB⟩
        have hcd := (re_holomorphic_grad_and_laplacian isOpen_ball hHd).1
        exact ((hcd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) hHre)).contDiffWithinAt
      laplacian_nonneg_pos := fun z hzB hzpos => by
        obtain ⟨ρ, hρ, _, H, hHd, hHre⟩ := hloc_hol z ⟨hpos_sub_U z hzB hzpos, hzB⟩
        have hpx_ev : partialX u =ᶠ[𝓝 z] partialX (fun x => (H x).re) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) (fun w hw => by
            have hev : u =ᶠ[𝓝 w] fun x => (H x).re := Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hHre
            simp [partialX, hev.fderiv_eq])
        have hpy_ev : partialY u =ᶠ[𝓝 z] partialY (fun x => (H x).re) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) (fun w hw => by
            have hev : u =ᶠ[𝓝 w] fun x => (H x).re := Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hHre
            simp [partialY, hev.fderiv_eq])
        have hlap : laplacianReal u z = laplacianReal (fun x => (H x).re) z := by
          simp [laplacianReal, partialX, partialY, hpx_ev.fderiv_eq, hpy_ev.fderiv_eq]
        rw [hlap, ((re_holomorphic_grad_and_laplacian isOpen_ball hHd).2 z (mem_ball_self hρ)).2.2.2] }

/-- **Blaschke Maximum-Modulus Markov Majorant (Theorem 1.2 Step 1, line 699):**
    If `P` is normalized (`deg = d ≥ 2`), `U = connectedComponentIn (P⁻¹' ball A r) p₀` has
    `∀ z ∈ U, ‖P'(z)‖ ≤ M` (`M > 0`), `ξ : U ≃ rightHalfPlane`, and `K ⊆ (criticalCopies P).filter (· ∈ U)`,
    then for EVERY `z ∈ U` with `P'(z) ≠ 0`:
    `(K.map (fun c => -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).sum ≤ Real.log M - Real.log ‖P.derivative.eval z‖`! -/
theorem greenSum_le_log_markov_div_deriv
    {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {A p₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M) (hp₀ : P.eval p₀ ∈ Metric.ball A r)
    (hbound : ∀ z ∈ connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀, ‖P.derivative.eval z‖ ≤ M)
    {ξ : ℂ → ℂ}
    (hξ_diff : DifferentiableOn ℂ ξ (connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀))
    (hξ_bij : BijOn ξ (connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀) rightHalfPlane)
    (K : Multiset ℂ) (hK_le : K ≤ (criticalCopies P).filter (fun c => c ∈ connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀))
    {z : ℂ} (hz : z ∈ connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀) (hz_reg : P.derivative.eval z ≠ 0) :
    (K.map (fun c => -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).sum ≤
      Real.log M - Real.log ‖P.derivative.eval z‖ := by
  let U := connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀
  have hU_open : IsOpen U := (isOpen_ball.preimage P.continuous).connectedComponentIn
  have hU_nh : HasNoHoles U := by
    convert hasNoHoles_polySublevel_component P A r (by rw [hP.1]; omega) (by simpa [mem_ball, dist_eq_norm] using hp₀) using 2
    ext z; simp [mem_ball, dist_eq_norm]
  -- Transfer `U` to `𝔻` via Cayley `φ(w) := (ξ w - 1) / (ξ w + 1)`, with inverse `ψ : 𝔻 ≃ U`!
  let cay : ℂ → ℂ := fun W => (W - 1) / (W + 1)
  have hcay_den : ∀ W ∈ rightHalfPlane, W + 1 ≠ 0 := fun W hW h0 => by
    have := congrArg Complex.re h0; simp at this; linarith [show 0 < W.re from hW]
  let φ : ℂ → ℂ := fun w => cay (ξ w)
  have hφ_bij : BijOn φ U (Metric.ball 0 1) := by
    refine ⟨fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun ζ hζ => ?_⟩
    · rw [mem_ball_zero_iff]; dsimp [φ, cay]; rw [norm_div, div_lt_one (norm_pos_iff.mpr (hcay_den _ (hξ_bij.mapsTo hw)))]
      have hsq : ‖ξ w + 1‖ ^ 2 - ‖ξ w - 1‖ ^ 2 = 4 * (ξ w).re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero]; ring
      nlinarith [norm_nonneg (ξ w + 1), norm_nonneg (ξ w - 1), show 0 < (ξ w).re from hξ_bij.mapsTo hw]
    · have hd1 := hcay_den _ (hξ_bij.mapsTo hw₁); have hd2 := hcay_den _ (hξ_bij.mapsTo hw₂)
      have hcross := (div_eq_div_iff hd1 hd2).mp heq
      exact hξ_bij.injOn hw₁ hw₂ (by linear_combination hcross / 2)
    · have h1m : 1 - ζ ≠ 0 := fun h0 => by
        have hlt := mem_ball_zero_iff.mp hζ; rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
      set W : ℂ := (1 + ζ) / (1 - ζ)
      have hW : W ∈ rightHalfPlane := by
        change 0 < W.re; dsimp [W]; rw [cayley_poisson_re_eq (by simp : ‖(1 : ℂ)‖ = 1) h1m]
        have hlt := mem_ball_zero_iff.mp hζ; have hnum : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
        have hden : 0 < ‖1 - ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1m); positivity
      obtain ⟨w, hwU, hξw⟩ := hξ_bij.surjOn hW
      refine ⟨w, hwU, ?_⟩; dsimp [φ, cay]; rw [hξw]; dsimp [W]; field_simp [h1m, hcay_den W hW]; ring
  let ψ : ℂ → ℂ := Function.invFunOn φ U
  have hψ_bij : BijOn ψ (Metric.ball 0 1) U :=
    ⟨fun ζ hζ => Function.invFunOn_mem (hφ_bij.surjOn hζ),
      hφ_bij.invOn_invFunOn.2.injOn,
      fun w hw => ⟨φ w, hφ_bij.mapsTo hw, hφ_bij.invOn_invFunOn.1 hw⟩⟩
  have hψφ : ∀ w ∈ U, ψ (φ w) = w := fun w hw => hφ_bij.injOn (hψ_bij.mapsTo (hφ_bij.mapsTo hw)) hw (hφ_bij.invOn_invFunOn.2 (hφ_bij.mapsTo hw))
  have hφψ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ (ψ ζ) = ζ := fun ζ hζ => hφ_bij.invOn_invFunOn.2 hζ
  have hφ_diff : DifferentiableOn ℂ φ U :=
    (hξ_diff.sub (differentiableOn_const 1)).div (hξ_diff.add (differentiableOn_const 1)) (fun w hw => hcay_den _ (hξ_bij.mapsTo hw))
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := by
    intro ζ hζ
    set w := ψ ζ
    have hwU : w ∈ U := hψ_bij.mapsTo hζ
    have hd_ne : deriv φ w ≠ 0 := deriv_ne_zero_of_injOn hU_open hφ_diff hφ_bij.injOn w hwU
    have hsd : HasStrictDerivAt φ (deriv φ w) w := (hφ_diff.analyticAt (hU_open.mem_nhds hwU)).hasStrictDerivAt
    let hsf := hsd.hasStrictFDerivAt_equiv hd_ne
    let e := hsf.toOpenPartialHomeomorph φ
    have hw_src : w ∈ e.source := hsf.mem_toOpenPartialHomeomorph_source
    have hζ_tgt : ζ ∈ e.target := by rw [← hφψ ζ hζ]; exact e.map_source hw_src
    have hev : ψ =ᶠ[𝓝 ζ] e.symm := by
      have hc := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hζ_tgt)
      have hleft : e.symm ζ = w := by rw [← hφψ ζ hζ]; exact e.left_inv hw_src
      filter_upwards [e.open_target.mem_nhds hζ_tgt,
        hc.tendsto.eventually (by rw [hleft]; exact hU_open.mem_nhds hwU)] with u hu1 hu2
      have h1 : φ (e.symm u) = u := e.right_inv hu1
      conv_lhs => rw [← h1]
      exact hψφ _ hu2
    have hloc := hsd.to_localInverse hd_ne
    rw [hφψ ζ hζ] at hloc
    exact (hloc.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  -- For every `c ∈ K`, set `a_c := φ c ∈ 𝔻`; note `‖(ξ z - ξ c) / (ξ z + star (ξ c))‖ = ‖(φ z - a_c) / (1 - star a_c * φ z)‖`!
  have hmob_eq : ∀ w ∈ U, ∀ c ∈ U,
      ‖(ξ w - ξ c) / (ξ w + star (ξ c))‖ = ‖(φ w - φ c) / (1 - star (φ c) * φ w)‖ := by
    intro w hw c hc
    have h1 := hcay_den _ (hξ_bij.mapsTo hw); have h2 := hcay_den _ (hξ_bij.mapsTo hc)
    have h2s : star (ξ c) + 1 ≠ 0 := by intro h0; apply h2; have := congrArg star h0; simpa using this
    have hden_w : ξ w + star (ξ c) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this
      linarith [show 0 < (ξ w).re from hξ_bij.mapsTo hw, show 0 < (ξ c).re from hξ_bij.mapsTo hc]
    have hden_φ : 1 - star (φ c) * φ w ≠ 0 := fun h0 => by
      have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg (φ c), norm_nonneg (φ w), mem_ball_zero_iff.mp (hφ_bij.mapsTo hc), mem_ball_zero_iff.mp (hφ_bij.mapsTo hw)]
    have halg : (φ w - φ c) / (1 - star (φ c) * φ w) =
        ((star (ξ c) + 1) / (ξ c + 1)) * ((ξ w - ξ c) / (ξ w + star (ξ c))) := by
      dsimp [φ, cay] at hden_φ ⊢
      simp only [Complex.star_def, map_div₀, map_sub, map_add, map_one] at h2s hden_w hden_φ ⊢
      rw [div_eq_iff hden_φ]; field_simp [h1, h2, h2s, hden_w]; ring
    have hns : ‖star (ξ c) + 1‖ = ‖ξ c + 1‖ := by
      have : star (ξ c) + 1 = star (ξ c + 1) := by simp
      rw [this, norm_star]
    have hunit : ‖(star (ξ c) + 1) / (ξ c + 1)‖ = 1 := by
      rw [norm_div, hns, div_self (norm_ne_zero_iff.mpr h2)]
    rw [halg, norm_mul, hunit, one_mul]
  -- Define finite Blaschke product `B(ζ) := ∏_{c ∈ K} (ζ - φ c) / (1 - star (φ c) * ζ)` and prove `‖P'(ψ ζ) / M‖ ≤ ‖B ζ‖` on `𝔻`!
  -- Inductively factor out one Blaschke factor `(ζ - a) / (1 - star a * ζ)` at a time from `f(ζ) := P'(ψ ζ) / M`!
  -- WAIT: factoring out ONE zero `a = φ c` at a time via Schwarz / removable singularity on `𝔻` is SO CLEAN!
  have hdiv_step : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (Metric.ball 0 1) →
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1) →
      ∀ (a : ℂ), ‖a‖ < 1 → g a = 0 →
      ∃ g₁ : ℂ → ℂ, DifferentiableOn ℂ g₁ (Metric.ball 0 1) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖g₁ ζ‖ ≤ 1) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) 1, g ζ = ((ζ - a) / (1 - star a * ζ)) * g₁ ζ) := by
    intro g hg_d hg_le1 a ha hga0
    have h1m_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - star a * ζ ≠ 0 := fun ζ hζ h0 => by
      have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg a, norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
    -- `g_raw ζ := dslope g a ζ * (1 - star a * ζ)` is holomorphic on `ball 0 1`!
    let g₁ : ℂ → ℂ := fun ζ => dslope g a ζ * (1 - star a * ζ)
    have hg₁_d : DifferentiableOn ℂ g₁ (Metric.ball 0 1) :=
      ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ha))).mpr hg_d).mul
        ((differentiableOn_const 1).sub ((differentiableOn_const (star a)).mul differentiableOn_id))
    have hg_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, g ζ = ((ζ - a) / (1 - star a * ζ)) * g₁ ζ := fun ζ hζ => by
      dsimp [g₁]
      have h1 : (ζ - a) * dslope g a ζ = g ζ := by
        have := sub_smul_dslope g a ζ; rw [hga0, sub_zero, smul_eq_mul] at this; exact this
      have h1m' : 1 - (starRingEnd ℂ) a * ζ ≠ 0 := h1m_ne ζ hζ
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ h1m', h1]
    -- Maximum modulus on `closedBall 0 ρ` (`ρ ↑ 1`): `‖g₁ ζ‖ ≤ 1` for all `ζ ∈ ball 0 1`!
    have hg₁_le1 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖g₁ ζ‖ ≤ 1 := by
      intro ζ hζ
      have hlim : Tendsto (fun ρ : ℝ => (1 + ‖a‖ * ρ) / (ρ - ‖a‖)) (𝓝[<] (1 : ℝ)) (𝓝 ((1 + ‖a‖ * 1) / (1 - ‖a‖))) := by
        have hc : ContinuousAt (fun ρ : ℝ => (1 + ‖a‖ * ρ) / (ρ - ‖a‖)) 1 :=
          (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.div
            (continuous_id.sub continuous_const).continuousAt (by linarith)
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      -- Even sharper: on `‖u‖ = ρ` (`max ‖a‖ ‖ζ‖ < ρ < 1`), `‖(u - a) / (1 - star a * u)‖ ≥ (ρ - ‖a‖) / (1 - ‖a‖ ρ) → 1` as `ρ ↑ 1`!
      have hbd_ρ : ∀ ρ : ℝ, max ‖a‖ ‖ζ‖ < ρ → ρ < 1 → ‖g₁ ζ‖ ≤ (1 - ‖a‖ * ρ) / (ρ - ‖a‖) := by
        intro ρ hρ_lo hρ1
        have ha_lt_ρ : ‖a‖ < ρ := lt_of_le_of_lt (le_max_left _ _) hρ_lo
        have hζ_lt_ρ : ‖ζ‖ < ρ := lt_of_le_of_lt (le_max_right _ _) hρ_lo
        have hsph : ∀ u ∈ Metric.sphere (0 : ℂ) ρ, ‖g₁ u‖ ≤ (1 - ‖a‖ * ρ) / (ρ - ‖a‖) := fun u hu => by
          have hu_n : ‖u‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hu
          have hu_B : u ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hu_n]; exact hρ1
          have hmob_lo : (ρ - ‖a‖) / (1 - ‖a‖ * ρ) ≤ ‖(u - a) / (1 - star a * u)‖ := by
            have h1ma_pos : 0 < 1 - ‖a‖ * ρ := by nlinarith [norm_nonneg a]
            have hden_pos : 0 < ‖1 - star a * u‖ := norm_pos_iff.mpr (h1m_ne u hu_B)
            rw [norm_div, div_le_div_iff₀ h1ma_pos hden_pos]
            have hsq_diff : (1 - ‖a‖ * ρ) ^ 2 * ‖u - a‖ ^ 2 - (ρ - ‖a‖) ^ 2 * ‖1 - star a * u‖ ^ 2 =
                2 * (1 - ρ ^ 2) * (1 - ‖a‖ ^ 2) * (‖a‖ * ρ - (star a * u).re) := by
              have h1' : ‖u - a‖ ^ 2 = ρ ^ 2 + ‖a‖ ^ 2 - 2 * (star a * u).re := by
                rw [← hu_n, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
                simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
                  Complex.conj_re, Complex.conj_im]; ring
              have h2' : ‖1 - star a * u‖ ^ 2 = 1 + ‖a‖ ^ 2 * ρ ^ 2 - 2 * (star a * u).re := by
                have h3 : ‖star a * u‖ ^ 2 = ‖a‖ ^ 2 * ρ ^ 2 := by rw [norm_mul, norm_star, hu_n, mul_pow]
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
                have h4 : (star a * u).re ^ 2 + (star a * u).im ^ 2 = ‖a‖ ^ 2 * ρ ^ 2 := by
                  rw [← h3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
                linarith
              rw [h1', h2']; ring
            have hre_le : (star a * u).re ≤ ‖a‖ * ρ := by
              calc (star a * u).re ≤ ‖star a * u‖ := Complex.re_le_norm _
                _ = ‖a‖ * ρ := by rw [norm_mul, norm_star, hu_n]
            have hnn : 0 ≤ (1 - ‖a‖ * ρ) ^ 2 * ‖u - a‖ ^ 2 - (ρ - ‖a‖) ^ 2 * ‖1 - star a * u‖ ^ 2 := by
              rw [hsq_diff]
              have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
              have : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
              have : 0 ≤ ‖a‖ * ρ - (star a * u).re := by linarith
              positivity
            nlinarith [mul_nonneg h1ma_pos.le (norm_nonneg (u - a)), mul_nonneg (sub_pos.mpr ha_lt_ρ).le hden_pos.le]
          have h1 := congrArg norm (hg_eq u hu_B)
          rw [norm_mul] at h1
          have hle1 := hg_le1 u hu_B
          rw [h1] at hle1
          have hmob_pos : 0 < (ρ - ‖a‖) / (1 - ‖a‖ * ρ) := div_pos (by linarith) (by nlinarith [norm_nonneg a])
          have hprod : ((ρ - ‖a‖) / (1 - ‖a‖ * ρ)) * ‖g₁ u‖ ≤ 1 :=
            (mul_le_mul_of_nonneg_right hmob_lo (norm_nonneg _)).trans hle1
          rw [le_div_iff₀ (by linarith : 0 < ρ - ‖a‖)]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by nlinarith [norm_nonneg a] : 0 < 1 - ‖a‖ * ρ)] at hprod
          linarith
        exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
          ⟨hg₁_d.mono (Metric.ball_subset_ball hρ1.le), (hg₁_d.mono (closedBall_subset_ball hρ1)).continuousOn.mono closure_ball_subset_closedBall⟩
          (fun u hu => hsph u (frontier_ball_subset_sphere hu)) (subset_closure (by rw [mem_ball_zero_iff]; exact hζ_lt_ρ))
      have hlim_1 : Tendsto (fun ρ : ℝ => (1 - ‖a‖ * ρ) / (ρ - ‖a‖)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        have hc : ContinuousAt (fun ρ : ℝ => (1 - ‖a‖ * ρ) / (ρ - ‖a‖)) 1 :=
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.div
            (continuous_id.sub continuous_const).continuousAt (by linarith)
        have hval : (1 - ‖a‖ * 1) / (1 - ‖a‖) = 1 := by rw [mul_one, div_self (by linarith)]
        have ht1 : Tendsto (fun ρ : ℝ => (1 - ‖a‖ * ρ) / (ρ - ‖a‖)) (𝓝[<] (1 : ℝ)) (𝓝 ((1 - ‖a‖ * 1) / (1 - ‖a‖))) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        rwa [hval] at ht1
      exact ge_of_tendsto hlim_1 (Filter.eventually_of_mem (Ioo_mem_nhdsLT (max_lt ha (mem_ball_zero_iff.mp hζ)))
        fun ρ hρ => hbd_ρ ρ hρ.1 hρ.2)
    exact ⟨g₁, hg₁_d, hg₁_le1, hg_eq⟩
  -- Factor `P'(ψ ζ) / M` across EVERY copy in `K` by induction on `K` (tracking `analyticOrderAt`!)
  have hP'_ne : P.derivative ≠ 0 := fun h0 => by
    have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
  have hfac_ind : ∀ (S : Multiset ℂ), S ≤ (criticalCopies P).filter (fun c => c ∈ U) →
      ∃ gS : ℂ → ℂ, DifferentiableOn ℂ gS (Metric.ball 0 1) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖gS ζ‖ ≤ 1) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) 1, P.derivative.eval (ψ ζ) / (M : ℂ) =
          (S.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod * gS ζ) := by
    intro S hS
    induction S using Multiset.induction_on with
    | empty =>
      refine ⟨fun ζ => P.derivative.eval (ψ ζ) / (M : ℂ),
        (P.derivative.differentiable.differentiableOn.comp hψ_diff (mapsTo_univ _ _)).div_const _,
        fun ζ hζ => by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]; exact hbound _ (hψ_bij.mapsTo hζ),
        fun _ _ => by simp⟩
    | cons c₀ S' ih =>
      obtain ⟨gS', hgS'_d, hgS'_le1, hgS'_eq⟩ := ih ((Multiset.le_cons_self S' c₀).trans hS)
      have hc₀_U : c₀ ∈ U := (Multiset.mem_filter.mp (Multiset.subset_of_le hS (Multiset.mem_cons_self c₀ S'))).2
      have ha₀ : ‖φ c₀‖ < 1 := mem_ball_zero_iff.mp (hφ_bij.mapsTo hc₀_U)
      -- Prove `gS' (φ c₀) = 0` by comparing `analyticOrderAt` of both sides at `φ c₀`!
      have hgS'_zero : gS' (φ c₀) = 0 := by
        by_contra hnz
        have hLHS_ord : analyticOrderAt (fun ζ => P.derivative.eval (ψ ζ) / (M : ℂ)) (φ c₀) =
            ((P.derivative.rootMultiplicity c₀ : ℕ) : ENat) := by
          have h1 : AnalyticAt ℂ (fun ζ => P.derivative.eval (ψ ζ)) (φ c₀) :=
            (P.derivative.differentiable.analyticAt _).comp (hψ_diff.analyticAt (isOpen_ball.mem_nhds (hφ_bij.mapsTo hc₀_U)))
          have hdiv_eq : (fun ζ => P.derivative.eval (ψ ζ) / (M : ℂ)) = (fun ζ => P.derivative.eval (ψ ζ)) * (fun _ => ((M : ℂ)⁻¹)) := by
            ext ζ; simp [div_eq_mul_inv]
          rw [hdiv_eq, analyticOrderAt_mul h1 analyticAt_const,
            analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne')), add_zero]
          have hdψ_nz : deriv ψ (φ c₀) ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ_diff hψ_bij.injOn (φ c₀) (hφ_bij.mapsTo hc₀_U)
          have hord := analyticOrderAt_poly_comp_bihol hP'_ne (hψ_diff.analyticAt (isOpen_ball.mem_nhds (hφ_bij.mapsTo hc₀_U))) hdψ_nz
          rw [← Polynomial.count_roots]
          rwa [hψφ c₀ hc₀_U] at hord
        -- RHS has `analyticOrderAt = Multiset.count c₀ S' < Multiset.count c₀ (c₀ ::ₘ S') ≤ rootMultiplicity c₀`, contradiction!
        have hRHS_ord : analyticOrderAt (fun ζ => (S'.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod * gS' ζ) (φ c₀) =
            ((Multiset.count c₀ S' : ℕ) : ENat) := by
          have hprod_an : ∀ (T : Multiset ℂ), (∀ c ∈ T, c ∈ U) →
              AnalyticAt ℂ (fun ζ => (T.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod) (φ c₀) ∧
              analyticOrderAt (fun ζ => (T.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod) (φ c₀) =
                ((Multiset.count c₀ T : ℕ) : ENat) := by
            intro T hT
            induction T using Multiset.induction_on with
            | empty => simp [analyticAt_const, analyticOrderAt_eq_zero]
            | cons c T' ihT =>
              have hcU := hT c (Multiset.mem_cons_self c T')
              have h1m : 1 - star (φ c) * φ c₀ ≠ 0 := fun h0 => by
                have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_mul, norm_star, norm_one] at this
                nlinarith [norm_nonneg (φ c), norm_nonneg (φ c₀), mem_ball_zero_iff.mp (hφ_bij.mapsTo hcU), ha₀]
              have hfac_an : AnalyticAt ℂ (fun ζ => (ζ - φ c) / (1 - star (φ c) * ζ)) (φ c₀) :=
                (analyticAt_id.sub analyticAt_const).div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) h1m
              obtain ⟨hT'_an, hT'_ord⟩ := ihT (fun c' hc' => hT c' (Multiset.mem_cons_of_mem hc'))
              have hmul_eq : (fun ζ => ((c ::ₘ T').map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod) =
                  (fun ζ => (ζ - φ c) / (1 - star (φ c) * ζ)) * (fun ζ => (T'.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod) := by
                ext ζ; simp
              rw [hmul_eq]
              refine ⟨hfac_an.mul hT'_an, ?_⟩
              rw [analyticOrderAt_mul hfac_an hT'_an, hT'_ord]
              by_cases hceq : c = c₀
              · subst hceq
                have hfac_ord : analyticOrderAt (fun ζ => (ζ - φ c) / (1 - star (φ c) * ζ)) (φ c) = 1 := by
                  have hfeq : (fun ζ => (ζ - φ c) / (1 - star (φ c) * ζ)) =
                      (fun ζ => ζ - φ c) * (fun ζ => (1 - star (φ c) * ζ)⁻¹) := by ext ζ; simp [div_eq_mul_inv]
                  have hsub_an : AnalyticAt ℂ (fun ζ => ζ - φ c) (φ c) := analyticAt_id.sub analyticAt_const
                  have hinv_an : AnalyticAt ℂ (fun ζ => (1 - star (φ c) * ζ)⁻¹) (φ c) :=
                    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv h1m
                  have hsub_ord : analyticOrderAt (fun ζ => ζ - φ c) (φ c) = 1 :=
                    (hsub_an.analyticOrderAt_eq_natCast (n := 1)).mpr
                      ⟨fun _ => (1 : ℂ), analyticAt_const, one_ne_zero, Eventually.of_forall fun ζ => by simp⟩
                  rw [hfeq, analyticOrderAt_mul hsub_an hinv_an,
                    hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero h1m), add_zero, hsub_ord]
                rw [hfac_ord, Multiset.count_cons_self]; push_cast; ring
              · have hne_φ : φ c₀ - φ c ≠ 0 := sub_ne_zero.mpr fun h0 => hceq (hφ_bij.injOn hc₀_U hcU h0).symm
                have hfac_ord : analyticOrderAt (fun ζ => (ζ - φ c) / (1 - star (φ c) * ζ)) (φ c₀) = 0 :=
                  hfac_an.analyticOrderAt_eq_zero.mpr (div_ne_zero hne_φ h1m)
                rw [hfac_ord, zero_add, Multiset.count_cons_of_ne (Ne.symm hceq)]
          obtain ⟨hpa, hpo⟩ := hprod_an S' (fun c hc => (Multiset.mem_filter.mp (Multiset.subset_of_le ((Multiset.le_cons_self S' c₀).trans hS) hc)).2)
          have hgS'_an : AnalyticAt ℂ gS' (φ c₀) := hgS'_d.analyticAt (isOpen_ball.mem_nhds (hφ_bij.mapsTo hc₀_U))
          change analyticOrderAt ((fun ζ => (S'.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod) * gS') (φ c₀) = _
          rw [analyticOrderAt_mul hpa hgS'_an, hpo, hgS'_an.analyticOrderAt_eq_zero.mpr hnz, add_zero]
        have heq_ord : analyticOrderAt (fun ζ => P.derivative.eval (ψ ζ) / (M : ℂ)) (φ c₀) =
            analyticOrderAt (fun ζ => (S'.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod * gS' ζ) (φ c₀) :=
          analyticOrderAt_congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds (hφ_bij.mapsTo hc₀_U)) hgS'_eq)
        rw [hLHS_ord, hRHS_ord] at heq_ord
        have hcnt_eq : P.derivative.rootMultiplicity c₀ = Multiset.count c₀ S' := by exact_mod_cast heq_ord
        have hcnt_le : Multiset.count c₀ (c₀ ::ₘ S') ≤ Multiset.count c₀ ((criticalCopies P).filter (fun c => c ∈ U)) :=
          Multiset.count_le_of_le c₀ hS
        rw [Multiset.count_cons_self, Multiset.count_filter_of_pos hc₀_U, criticalCopies, Polynomial.count_roots] at hcnt_le
        omega
      obtain ⟨gS, hgS_d, hgS_le1, hgS'_fac⟩ := hdiv_step gS' hgS'_d hgS'_le1 (φ c₀) ha₀ hgS'_zero
      refine ⟨gS, hgS_d, hgS_le1, fun ζ hζ => ?_⟩
      rw [hgS'_eq ζ hζ, hgS'_fac ζ hζ, Multiset.map_cons, Multiset.prod_cons]; ring
  obtain ⟨gK, _, hgK_le1, hgK_eq⟩ := hfac_ind K hK_le
  -- Evaluate at `ζ := φ z`!
  have hζB : φ z ∈ Metric.ball (0 : ℂ) 1 := hφ_bij.mapsTo hz
  have hnorm_eq := congrArg norm (hgK_eq (φ z) hζB)
  rw [hψφ z hz, norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, norm_mul] at hnorm_eq
  have hprod_norm : ‖(K.map (fun c => (φ z - φ c) / (1 - star (φ c) * φ z))).prod‖ =
      (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod := by
    have h1 : ∀ (T : Multiset ℂ), (∀ c ∈ T, c ∈ U) →
        ‖(T.map (fun c => (φ z - φ c) / (1 - star (φ c) * φ z))).prod‖ =
        (T.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod := fun T hT => by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons c T' ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul,
          ih (fun c' hc' => hT c' (Multiset.mem_cons_of_mem hc')), hmob_eq z hz c (hT c (Multiset.mem_cons_self c T'))]
    exact h1 K (fun c hc => (Multiset.mem_filter.mp (Multiset.subset_of_le hK_le hc)).2)
  rw [hprod_norm] at hnorm_eq
  have hprod_pos : 0 < (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod := by
    have h1 : 0 < ‖P.derivative.eval z‖ / M := div_pos (norm_pos_iff.mpr hz_reg) hM
    rw [hnorm_eq] at h1
    by_contra hle; push_neg at hle
    have hnn : 0 ≤ (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod :=
      Multiset.prod_nonneg fun y hy => by rcases Multiset.mem_map.mp hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    have h0 : (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod = 0 := le_antisymm hle hnn
    rw [h0, zero_mul] at h1; exact lt_irrefl 0 h1
  have hle_prod : ‖P.derivative.eval z‖ / M ≤ (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod := by
    rw [hnorm_eq]; exact mul_le_of_le_one_right hprod_pos.le (hgK_le1 (φ z) hζB)
  have hlog := Real.log_le_log (div_pos (norm_pos_iff.mpr hz_reg) hM) hle_prod
  rw [Real.log_div (norm_ne_zero_iff.mpr hz_reg) hM.ne'] at hlog
  have hlog_prod : -Real.log (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod =
      (K.map (fun c => -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).sum := by
    have h1 : ∀ (T : Multiset ℂ), (∀ c ∈ T, ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖ ≠ 0) →
        -Real.log (T.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod =
        (T.map (fun c => -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).sum := fun T hT => by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons c T' ih =>
        have hnz1 := hT c (Multiset.mem_cons_self c T')
        have hnz2 : (T'.map (fun x => ‖(ξ z - ξ x) / (ξ z + star (ξ x))‖)).prod ≠ 0 := by
          intro h0; rcases Multiset.prod_eq_zero_iff.mp h0 with hm
          rcases Multiset.mem_map.mp hm with ⟨x, hx, hx0⟩; exact hT x (Multiset.mem_cons_of_mem hx) hx0
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Real.log_mul hnz1 hnz2, neg_add,
          ih (fun c' hc' => hT c' (Multiset.mem_cons_of_mem hc'))]
    exact h1 K fun c hc h0 => by
      have : (0 : ℝ) ∈ K.map (fun x => ‖(ξ z - ξ x) / (ξ z + star (ξ x))‖) := Multiset.mem_map.mpr ⟨c, hc, h0⟩
      rw [Multiset.prod_eq_zero this] at hprod_pos; exact lt_irrefl 0 hprod_pos
  linarith

/-! ### Part 2: L² Convergence of `d⁻¹ log |P_d'(d z)|` & Majorant Area Bound -/

/-- Exact polar L² integral of `log ‖w‖` on the unit disc `ball 0 1`:
    `∫ w in Metric.ball (0 : ℂ) 1, (Real.log ‖w‖) ^ 2 = Real.pi / 2`! -/
lemma integral_ball_one_log_norm_sq :
    (∫ w in Metric.ball (0 : ℂ) 1, (Real.log ‖w‖) ^ 2) = Real.pi / 2 := by
  -- Use `Complex.integral_comp_polarCoord_symm` (`r * (log r)²` integrated over `(0, 1) × (-π, π)` = `2π * (1/4) = π / 2`)!
  rw [← integral_indicator isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  -- Exact antiderivative of `r * (log r)²` on `(0, 1]`: `F(r) = (r² / 4) * (2 (log r)² - 2 log r + 1)`, `F(0⁺) = 0`, `F(1) = 1/4`!
  have hr_int : IntegrableOn (fun r : ℝ => r * (Real.log r) ^ 2) (Set.Ioo 0 1) volume ∧
      (∫ r in Set.Ioo (0 : ℝ) 1, r * (Real.log r) ^ 2) = 1 / 4 := by
    let F : ℝ → ℝ := fun r => (r ^ 2 / 4) * (2 * (Real.log r) ^ 2 - 2 * Real.log r + 1)
    have hF_d : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (r * (Real.log r) ^ 2) r := fun r hr => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (r / 2) r := by
        have := (hasDerivAt_pow 2 r).div_const 4; convert this using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => 2 * (Real.log x) ^ 2 - 2 * Real.log x + 1)
          (4 * Real.log r / r - 2 / r) r := by
        have hl := Real.hasDerivAt_log hr.1.ne'
        have ha := ((hl.pow 2).const_mul 2).sub (hl.const_mul 2) |>.add_const 1
        convert ha using 1; field_simp [hr.1.ne']; ring
      have h3 := h1.mul h2
      convert h3 using 1; field_simp [hr.1.ne']; ring
    have hlog_bd : ∀ r : ℝ, 0 < r → r < 1 → |Real.log r| ≤ 2 / Real.sqrt r := fun r hr0 hr1 => by
      rw [abs_of_neg (Real.log_neg hr0 hr1)]
      have h1 : Real.log (Real.sqrt r)⁻¹ ≤ (Real.sqrt r)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hr0))
      rw [Real.log_inv, Real.log_sqrt hr0.le] at h1
      rw [div_eq_mul_inv]; linarith
    have hF_lim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h5 : Tendsto (fun r : ℝ => 5 * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (5 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' (a := fun r => 5 * r) ?_ h5
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      rw [Real.norm_eq_abs]; dsimp [F]
      have h1 := hlog_bd r hr.1 hr.2
      have hsq_rt : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.1.le
      have h2 : (Real.log r) ^ 2 ≤ 4 / r := by
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, div_pow, hsq_rt] at this; norm_num at this; exact this
      have h3 : |Real.log r| ≤ 2 / r := by
        have hrt_ge : r ≤ Real.sqrt r := by nlinarith [hr.1, hr.2, Real.sqrt_nonneg r, hsq_rt]
        exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hr.1 hrt_ge)
      have habs : |2 * (Real.log r) ^ 2 - 2 * Real.log r + 1| ≤ 8 / r + 4 / r + 1 := by
        have h8 : 2 * (4 / r) = 8 / r := by ring
        have h4 : 2 * (2 / r) = 4 / r := by ring
        calc |2 * (Real.log r) ^ 2 - 2 * Real.log r + 1|
            ≤ |2 * (Real.log r) ^ 2 - 2 * Real.log r| + |1| := abs_add_le _ _
          _ ≤ |2 * (Real.log r) ^ 2| + |2 * Real.log r| + 1 := by rw [abs_one]; linarith [abs_sub (2 * (Real.log r) ^ 2) (2 * Real.log r)]
          _ = 2 * (Real.log r) ^ 2 + 2 * |Real.log r| + 1 := by rw [abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 8 / r + 4 / r + 1 := by linarith
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 4)]
      have hmul := mul_le_mul_of_nonneg_left habs (show 0 ≤ r ^ 2 / 4 by positivity)
      have hrew : r ^ 2 / 4 * (8 / r + 4 / r + 1) = 3 * r + r ^ 2 / 4 := by field_simp [hr.1.ne']; ring
      rw [hrew] at hmul; nlinarith [hr.1, hr.2]
    have hF_c1 : ContinuousAt F 1 := by
      dsimp [F]
      exact ((continuous_pow 2).div_const 4).continuousAt.mul
        ((((Real.continuousAt_log one_ne_zero).pow 2).const_mul 2).sub ((Real.continuousAt_log one_ne_zero).const_mul 2) |>.add continuousAt_const)
    have hF0 : F 0 = 0 := by simp [F]
    have hF1 : F 1 = 1 / 4 := by simp [F]
    have hint : IntegrableOn (fun r : ℝ => r * (Real.log r) ^ 2) (Set.Ioo 0 1) volume := by
      have hdom : IntegrableOn (fun _ : ℝ => (4 : ℝ)) (Set.Ioo 0 1) volume := integrableOn_const (by simp)
      refine hdom.mono' (measurable_id.mul ((Real.measurable_log).pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.1.le (sq_nonneg _))]
      have h1 := hlog_bd r hr.1 hr.2
      have h2 : (Real.log r) ^ 2 ≤ 4 / r := by
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, div_pow, Real.sq_sqrt hr.1.le] at this; norm_num at this; exact this
      have h3 := mul_le_mul_of_nonneg_left h2 hr.1.le
      rwa [mul_div_cancel₀ _ hr.1.ne'] at h3
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · rw [ContinuousWithinAt, hF0]
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hF_lim0 ε hε)
        rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
        refine ⟨δ, hδ, fun x ⟨hxB, hxI⟩ => ?_⟩
        rcases eq_or_lt_of_le hxI.1 with rfl | hx0
        · simpa [hF0] using hε
        · exact hδ_sub ⟨hxB, hx0⟩
      · rcases eq_or_lt_of_le hr.2 with rfl | hr1
        · exact hF_c1.continuousWithinAt
        · exact (hF_d r ⟨hr0, hr1⟩).continuousAt.continuousWithinAt
    have heq : (∫ r in Set.Ioo (0 : ℝ) 1, r * (Real.log r) ^ 2) = 1 / 4 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_d
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint),
        hF1, hF0, sub_zero]
    exact ⟨hint, heq⟩
  have hint_box : IntegrableOn (fun p : ℝ × ℝ => p.1 * (Real.log p.1) ^ 2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) volume :=
      integrableOn_const (by simp)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa [mul_one] using hr_int.1.mul_prod hconst
  have heq_ind : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun w => (Real.log ‖w‖) ^ 2) (Complex.polarCoord.symm p))
      ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun p : ℝ × ℝ => p.1 * (Real.log p.1) ^ 2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rintro ⟨ρ, θ⟩ ⟨hρ0, hθ⟩
    have hρ_pos : 0 < ρ := hρ0
    dsimp only
    by_cases hρ1 : ρ < 1
    · have hmem : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]; exact hρ1
      have hmemP : (ρ, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ_pos, hρ1⟩, hθ⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmemP, smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]
    · have hnot : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]; exact hρ1
      have hnotP : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ1 h.1.2
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnotP, smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq_ind,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_right.mpr (Set.prod_mono (fun ρ hρ => hρ.1) Subset.rfl),
    Measure.volume_eq_prod, setIntegral_prod _ hint_box]
  simp_rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi),
    show Real.pi - -Real.pi = 2 * Real.pi by ring, integral_const_mul, hr_int.2]
  ring

/-- Translation bound: for EVERY `u ∈ ℂ` with `‖u‖ < 1 / 2` and `0 < t ≤ 1 / 2`,
    `∫ z in Metric.ball (0 : ℂ) t, (Real.log ‖z - u‖) ^ 2 ≤ Real.pi / 2`! -/
lemma integral_ball_log_sub_sq_le {u : ℂ} (hu : ‖u‖ < 1 / 2) {t : ℝ} (ht0 : 0 < t) (ht12 : t ≤ 1 / 2) :
    IntegrableOn (fun z : ℂ => (Real.log ‖z - u‖) ^ 2) (Metric.ball (0 : ℂ) t) volume ∧
    (∫ z in Metric.ball (0 : ℂ) t, (Real.log ‖z - u‖) ^ 2) ≤ Real.pi / 2 := by
  have hsub : Metric.ball (0 : ℂ) t ⊆ Metric.ball u 1 := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖z‖ < t := mem_ball_zero_iff.mp hz
    calc ‖z - u‖ ≤ ‖z‖ + ‖u‖ := norm_sub_le _ _
      _ < 1 := by linarith
  have hint_ball1 : IntegrableOn (fun w : ℂ => (Real.log ‖w‖) ^ 2) (Metric.ball (0 : ℂ) 1) volume := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [integral_ball_one_log_norm_sq] at h0
    linarith [Real.pi_pos]
  have hind_eq : ∀ z : ℂ, (Metric.ball (0 : ℂ) 1).indicator (fun w : ℂ => (Real.log ‖w‖) ^ 2) (z - u) =
      (Metric.ball u 1).indicator (fun w : ℂ => (Real.log ‖w - u‖) ^ 2) z := fun z => by
    by_cases hz : z ∈ Metric.ball u 1
    · have hz' : z - u ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hz
      simp [hz, hz']
    · have hz' : z - u ∉ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hz
      simp [hz, hz']
  have hint_shift : IntegrableOn (fun z : ℂ => (Real.log ‖z - u‖) ^ 2) (Metric.ball u 1) volume := by
    have h1 : Integrable ((Metric.ball (0 : ℂ) 1).indicator (fun w : ℂ => (Real.log ‖w‖) ^ 2)) volume :=
      (integrable_indicator_iff isOpen_ball.measurableSet).mpr hint_ball1
    exact (integrable_indicator_iff isOpen_ball.measurableSet).mp
      ((h1.comp_sub_right u).congr (Eventually.of_forall hind_eq))
  have hint_t : IntegrableOn (fun z : ℂ => (Real.log ‖z - u‖) ^ 2) (Metric.ball (0 : ℂ) t) volume :=
    hint_shift.mono_set hsub
  refine ⟨hint_t, ?_⟩
  have hmono : (∫ z in Metric.ball (0 : ℂ) t, (Real.log ‖z - u‖) ^ 2) ≤
      ∫ z in Metric.ball u 1, (Real.log ‖z - u‖) ^ 2 :=
    setIntegral_mono_set hint_shift (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
  have hshift_eq : (∫ z in Metric.ball u 1, (Real.log ‖z - u‖) ^ 2) =
      ∫ w in Metric.ball (0 : ℂ) 1, (Real.log ‖w‖) ^ 2 := by
    rw [← integral_indicator isOpen_ball.measurableSet, ← integral_indicator isOpen_ball.measurableSet,
      ← MeasureTheory.integral_sub_right_eq_self (f := fun w : ℂ => (Metric.ball (0 : ℂ) 1).indicator (fun x => (Real.log ‖x‖) ^ 2) w) u]
    congr 1; ext z; exact (hind_eq z).symm
  rw [hshift_eq, integral_ball_one_log_norm_sq] at hmono
  exact hmono

/-- **Inner-Copy Log-Modulus Tail Vanishing (from Proposition 3.2(b) + Support on `𝕋`):**
    Under `d_k * D(P_k) → 1`, first inverse units, and weak convergence of empirical critical
    laws to `μ` supported on `𝕋 × {A}`:
    1. `((d_k - 1 : ℕ) : ℝ)⁻¹ * (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ < 1 / 2)).card : ℝ) → 0`;
    2. `((d_k - 1 : ℕ) : ℝ)⁻¹ * (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ < 1 / 2)).map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum → 0`! -/
theorem inner_crit_log_tail_tendsto_zero
    (d : ℕ → ℕ) (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A : ℂ)
    (hd2 : ∀ k, 2 ≤ d k) (hd_inf : Tendsto (fun k => (d k : ℝ)) atTop atTop)
    (hnorm : ∀ k, IsNormalized (d k) (P k))
    (hinv : ∀ k, IsFirstInverseBranch (P k) (f k) 1)
    (hD_lim : Tendsto (fun k => (d k : ℝ) * dualSmaleD0 (P k)) atTop (𝓝 1))
    (C_box : ℝ) (hCbox : 0 < C_box)
    (hev_box : ∀ᶠ k in atTop, ∀ c ∈ criticalCopies (P k), ‖c / (d k : ℂ)‖ ≤ C_box ∧ ‖(P k).eval c‖ ≤ C_box)
    (μ : (ℂ × ℂ → ℝ) → ℝ)
    (hweak : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      Tendsto (fun k => (((d k - 1 : ℕ) : ℝ)⁻¹) *
        ((criticalCopies (P k)).map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum) atTop (𝓝 (μ φ)))
    (hsupp_TA : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      (∀ p ∈ Metric.closedBall (0 : ℂ) C_box ×ˢ Metric.closedBall (0 : ℂ) C_box, 0 ≤ φ p) →
      (∀ u : ℂ, ‖u‖ = 1 → φ (u, A) = 0) → μ φ = 0) :
    Tendsto (fun k => (((d k - 1 : ℕ) : ℝ)⁻¹) *
      (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ < 1 / 2)).card : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun k => (((d k - 1 : ℕ) : ℝ)⁻¹) *
      (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ < 1 / 2)).map
        (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum) atTop (𝓝 0) := by
  -- Helper: for any `r ∈ (0, 3/4)`, fraction of critical copies with `‖c / d_k‖ ≤ r` tends to `0`!
  have hfrac_zero : ∀ r : ℝ, 0 < r → r < 3 / 4 →
      Tendsto (fun k => (((d k - 1 : ℕ) : ℝ)⁻¹) *
        (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ ≤ r)).card : ℝ)) atTop (𝓝 0) := by
    intro r hr0 hr34
    let ψ : ℂ × ℂ → ℝ := fun p => max 0 (min 1 ((3 / 4 - ‖p.1‖) / (3 / 4 - r)))
    have hψ_cont : Continuous ψ :=
      continuous_const.max (continuous_const.min ((continuous_const.sub (continuous_norm.comp continuous_fst)).div_const _))
    have hψ_bdd : ∃ M : ℝ, ∀ p, |ψ p| ≤ M := ⟨1, fun p => by
      rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)⟩
    have hψ_nn : ∀ p, 0 ≤ ψ p := fun p => le_max_left _ _
    have hψ_TA : ∀ u : ℂ, ‖u‖ = 1 → ψ (u, A) = 0 := fun u hu => by
      dsimp [ψ]; rw [hu]
      have hneg : (3 / 4 - 1) / (3 / 4 - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
      rw [min_eq_right (by linarith), max_eq_left hneg]
    have hμ0 : μ ψ = 0 := hsupp_TA ψ hψ_cont hψ_bdd (fun p _ => hψ_nn p) hψ_TA
    have hlim := hweak ψ hψ_cont hψ_bdd; rw [hμ0] at hlim
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hlim
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hpart := (Multiset.filter_add_not (fun c => ‖c / (d k : ℂ)‖ ≤ r) (criticalCopies (P k))).symm
    conv_rhs => rw [hpart, Multiset.map_add, Multiset.sum_add]
    have h1 : (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ ≤ r)).card : ℝ) ≤
        (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ ≤ r)).map (fun c => ψ (c / (d k : ℂ), (P k).eval c))).sum := by
      have heq : (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ ≤ r)).map (fun _ => (1 : ℝ))).sum =
          (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ ≤ r)).card : ℝ) := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
      rw [← heq]
      refine Multiset.sum_map_le_sum_map _ _ fun c hc => ?_
      have hle : ‖c / (d k : ℂ)‖ ≤ r := (Multiset.mem_filter.mp hc).2
      dsimp [ψ]
      have hge1 : 1 ≤ (3 / 4 - ‖c / (d k : ℂ)‖) / (3 / 4 - r) := (one_le_div (by linarith)).mpr (by linarith)
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    have h2 : 0 ≤ (((criticalCopies (P k)).filter (fun c => ¬ ‖c / (d k : ℂ)‖ ≤ r)).map
        (fun c => ψ (c / (d k : ℂ), (P k).eval c))).sum :=
      Multiset.sum_nonneg fun y hy => by rcases Multiset.mem_map.mp hy with ⟨_, _, rfl⟩; exact hψ_nn _
    linarith
  have hpart1 : Tendsto (fun k => (((d k - 1 : ℕ) : ℝ)⁻¹) *
      (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ < 1 / 2)).card : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) (hfrac_zero (1 / 2) (by norm_num) (by norm_num))
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hflt_le : (criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ < 1 / 2) ≤
        (criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ ≤ 1 / 2) :=
      Multiset.le_iff_count.mpr fun c => by
        rw [Multiset.count_filter, Multiset.count_filter]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.le h2
        · exact Nat.zero_le _
        · exact le_rfl
    exact_mod_cast Multiset.card_le_card hflt_le
  refine ⟨hpart1, ?_⟩
  -- Part 2: Split `{‖c / d_k‖ < 1/2}` at arbitrary small `t ∈ (0, 1/4)`:
  -- (a) `t * (R_k / d_k) < ‖c / d_k‖ < 1/2`: bounded by `|log(t c₁)| * (inner fraction → 0)`;
  -- (b) `‖c‖ / R_k ≤ t`: bounded by `prop_3_2_uniform_integrability_tail` → `O(√t * log(1 / t))`!
  -- First note `1 / 2 ≤ R_k / d_k ≤ C_box` eventually (`R_k := maxCritRadius (P k)`):
  have hR_bounds : ∀ᶠ k in atTop, (1 / 2 : ℝ) * (d k : ℝ) ≤ maxCritRadius (P k) ∧
      maxCritRadius (P k) ≤ C_box * (d k : ℝ) := by
    filter_upwards [hev_box, (hfrac_zero (1 / 2) (by norm_num) (by norm_num)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hkb hfr
    have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
    have hn_pos : (0 : ℝ) < ((d k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
    have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by
      have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
    have hfin : (criticalPoints (P k)).Finite :=
      (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).1
    have hne : (criticalPoints (P k)).Nonempty :=
      (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).2.1
    constructor
    · -- Since fraction with `‖c / d_k‖ ≤ 1 / 2` is `< 1 / 2`, some critical copy has `‖c / d_k‖ > 1 / 2`!
      have hex : ∃ c ∈ criticalCopies (P k), 1 / 2 < ‖c / (d k : ℂ)‖ := by
        by_contra hall; push_neg at hall
        have hflt : (criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ ≤ 1 / 2) = criticalCopies (P k) :=
          Multiset.filter_eq_self.mpr hall
        have hcard : (criticalCopies (P k)).card = d k - 1 := by
          have hdeg' : (P k).derivative.natDegree = d k - 1 := by
            exact natDegree_derivative_eq_sub_one (hd2 k) (hnorm k).1
          dsimp [criticalCopies]; rw [(IsAlgClosed.splits (P k).derivative).natDegree_eq_card_roots.symm, hdeg']
        rw [hflt, hcard, inv_mul_cancel₀ hn_pos.ne'] at hfr; linarith
      rcases hex with ⟨c, hc, hc_gt⟩
      rw [norm_div, Complex.norm_natCast, lt_div_iff₀ hd_pos] at hc_gt
      have hle_R : ‖c‖ ≤ maxCritRadius (P k) := le_csSup (hfin.image _).bddAbove ⟨c, (Polynomial.mem_roots hP'_ne).mp hc, rfl⟩
      linarith
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨c, hc, rfl⟩
      have hb := (hkb c ((Polynomial.mem_roots hP'_ne).mpr hc)).1
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hd_pos] at hb; exact hb
  -- Show `∀ ε > 0, ∀ᶠ k, LHS ≤ ε`!
  rw [Metric.tendsto_atTop]; intro ε hε
  -- Pick `t ∈ (0, 1/4)` small enough that `√(8 t) + (log(1/t)/log 2) * √(16 t) < ε / 8`!
  have ht_lim : Tendsto (fun t : ℝ => Real.sqrt (8 * t) + (Real.log (1 / t) / Real.log 2) * Real.sqrt (16 * t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.sqrt (8 * t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h8 : Tendsto (fun t : ℝ => 8 * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (8 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h8
    have h2 : Tendsto (fun t : ℝ => (Real.log (1 / t) / Real.log 2) * Real.sqrt (16 * t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      -- For `t ∈ (0, 1)`, `0 ≤ log (1/t) = 4 log (t^(-1/4)) ≤ 4 t^(-1/4)`, so `log(1/t) √(16 t) ≤ 16 t^(1/4) → 0`!
      have hrt4 : Tendsto (fun t : ℝ => 16 / Real.log 2 * Real.sqrt (Real.sqrt t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [mul_zero] using (((Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (16 / Real.log 2)
      refine squeeze_zero' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht =>
        mul_nonneg (div_nonneg (Real.log_nonneg ((one_le_div ht.1).mpr ht.2.le)) (Real.log_pos one_lt_two).le) (Real.sqrt_nonneg _))
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht => ?_) hrt4
      have hrt4_pos : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht.1)
      have hlog_le : Real.log (1 / t) ≤ 4 / Real.sqrt (Real.sqrt t) := by
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hrt4_pos)
        rw [Real.log_inv, Real.log_sqrt (Real.sqrt_nonneg t), Real.log_sqrt ht.1.le] at hle
        rw [one_div, Real.log_inv, div_eq_mul_inv]; linarith
      have hrt16 : Real.sqrt (16 * t) = 4 * Real.sqrt t := by
        rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hrt_sq : Real.sqrt (Real.sqrt t) * Real.sqrt (Real.sqrt t) = Real.sqrt t := Real.mul_self_sqrt (Real.sqrt_nonneg t)
      rw [hrt16, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
      have hmul := mul_le_mul_of_nonneg_right hlog_le (show 0 ≤ 4 * Real.sqrt t by positivity)
      have hrew : 4 / Real.sqrt (Real.sqrt t) * (4 * Real.sqrt t) = 16 * Real.sqrt (Real.sqrt t) := by
        have h0 : 4 / Real.sqrt (Real.sqrt t) * (4 * (Real.sqrt (Real.sqrt t) * Real.sqrt (Real.sqrt t))) = 16 * Real.sqrt (Real.sqrt t) := by
          field_simp [hrt4_pos.ne']; ring
        rwa [hrt_sq] at h0
      linarith
    simpa using h1.add h2
  obtain ⟨t, ht0, ht_lt, ht_small⟩ : ∃ t : ℝ, 0 < t ∧ t < min (1 / 4) (1 / (4 * C_box)) ∧
      Real.sqrt (8 * t) + (Real.log (1 / t) / Real.log 2) * Real.sqrt (16 * t) < ε / 8 := by
    have hev := (ht_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).and
      (Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by positivity : (0 : ℝ) < 1 / (4 * C_box))))
    obtain ⟨t, h1, h2⟩ := hev.exists
    exact ⟨t, h2.1, h2.2, h1⟩
  have ht12 : t ≤ 1 / 2 := (lt_of_lt_of_le ht_lt (min_le_left _ _)).le.trans (by norm_num)
  -- Constants for large `k`:
  let M_mid : ℝ := |Real.log (t / 2)| + |Real.log C_box| + 2
  have hMmid_pos : 0 < M_mid := by dsimp [M_mid]; positivity
  have hev_all : ∀ᶠ k in atTop,
      (((d k - 1 : ℕ) : ℝ)⁻¹) *
        (((criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ < 1 / 2)).map
          (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum < ε := by
    filter_upwards [hR_bounds, hD_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hd_inf.eventually (Filter.eventually_gt_atTop (max (2 / t) 4)),
      hpart1.eventually (Iio_mem_nhds (div_pos hε (by positivity : 0 < 4 * M_mid)))] with k ⟨hR_lo, hR_hi⟩ hD2 hd_big hfr_small
    have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
    have hn_pos : (0 : ℝ) < ((d k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
    have hR_pos : 0 < maxCritRadius (P k) := by nlinarith
    -- Every `c` with `‖c / d_k‖ < 1/2` has `|Real.log ‖c / d_k‖| = -Real.log ‖c / d_k‖`:
    -- Split into `‖c‖ / R_k ≤ t` (where `-log ‖c / d_k‖ = -log (‖c‖ / R_k) - log (R_k / d_k) ≤ -log (‖c‖ / R_k) + log 2`)
    -- and `t < ‖c‖ / R_k` (where `‖c / d_k‖ > t * (R_k / d_k) ≥ t / 2`, so `-log ‖c / d_k‖ ≤ |log(t / 2)| ≤ M_mid`)!
    set S_in := (criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ < 1 / 2)
    set S_tiny := S_in.filter (fun c => ‖c‖ / maxCritRadius (P k) ≤ t)
    set S_mid := S_in.filter (fun c => ¬ ‖c‖ / maxCritRadius (P k) ≤ t)
    have hsplit : (S_in.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum =
        (S_tiny.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum +
        (S_mid.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum := by
      have h := (Multiset.filter_add_not (fun c => ‖c‖ / maxCritRadius (P k) ≤ t) S_in).symm
      conv_lhs => rw [h, Multiset.map_add, Multiset.sum_add]
    have hmid_le : (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_mid.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum < ε / 2 := by
      have hterm : ∀ c ∈ S_mid, |Real.log ‖c / (d k : ℂ)‖| ≤ M_mid := fun c hc => by
        have hlt12 : ‖c / (d k : ℂ)‖ < 1 / 2 := (Multiset.mem_filter.mp (Multiset.mem_filter.mp hc).1).2
        have hgt_t : t < ‖c‖ / maxCritRadius (P k) := not_le.mp (Multiset.mem_filter.mp hc).2
        have hge_t2 : t / 2 < ‖c / (d k : ℂ)‖ := by
          rw [norm_div, Complex.norm_natCast]
          have h1 : t * maxCritRadius (P k) < ‖c‖ := (lt_div_iff₀ hR_pos).mp hgt_t
          rw [div_lt_div_iff₀ (by norm_num) hd_pos]; nlinarith
        rw [abs_of_neg (Real.log_neg (by linarith) (by linarith))]
        have h1 : Real.log (t / 2) ≤ Real.log ‖c / (d k : ℂ)‖ := Real.log_le_log (by positivity) hge_t2.le
        have h2 : -Real.log (t / 2) ≤ |Real.log (t / 2)| := neg_le_abs _
        dsimp [M_mid]; linarith [abs_nonneg (Real.log C_box)]
      have hsum_le : (S_mid.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum ≤ (S_in.card : ℝ) * M_mid := by
        have h1 := Multiset.sum_map_le_sum_map _ _ hterm
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h1
        have hcard_le : (S_mid.card : ℝ) ≤ (S_in.card : ℝ) := by exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      have hfr_m : (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.card : ℝ) * M_mid < ε / 4 := by
        have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * M_mid)).mp hfr_small
        linarith
      linarith
    have htiny_le : (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_tiny.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum < ε / 2 := by
      -- For every `c ∈ S_tiny`, `|log ‖c / d_k‖| = -log (‖c‖ / R_k) - log (R_k / d_k) ≤ -log (‖c‖ / R_k) + M_mid`!
      have hterm : ∀ c ∈ S_tiny, |Real.log ‖c / (d k : ℂ)‖| ≤ -Real.log (‖c‖ / maxCritRadius (P k)) + M_mid := fun c hc => by
        have hlt12 : ‖c / (d k : ℂ)‖ < 1 / 2 := (Multiset.mem_filter.mp (Multiset.mem_filter.mp hc).1).2
        have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by
          have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
        have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num)
          (first_inverse_crit_ge_quarter (hnorm k) (hinv k) ((Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp (Multiset.mem_filter.mp hc).1).1))
        rw [abs_of_neg (Real.log_neg (by rw [norm_div, Complex.norm_natCast]; positivity) (by linarith))]
        have hfac : ‖c / (d k : ℂ)‖ = (‖c‖ / maxCritRadius (P k)) * (maxCritRadius (P k) / (d k : ℝ)) := by
          rw [norm_div, Complex.norm_natCast]; field_simp [hR_pos.ne', hd_pos.ne']
        rw [hfac, Real.log_mul (div_pos hc_pos hR_pos).ne' (div_pos hR_pos hd_pos).ne']
        have hR_ge_half : (1 / 2 : ℝ) ≤ maxCritRadius (P k) / (d k : ℝ) := (le_div_iff₀ hd_pos).mpr hR_lo
        have hlog_R : -Real.log (maxCritRadius (P k) / (d k : ℝ)) ≤ Real.log 2 := by
          have := Real.log_le_log (by norm_num) hR_ge_half; rw [one_div, Real.log_inv] at this; linarith
        have hlog2 : Real.log 2 < 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp [M_mid]; linarith [abs_nonneg (Real.log (t / 2)), abs_nonneg (Real.log C_box)]
      have hsum1 : (S_tiny.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum ≤
          (((criticalCopies (P k)).filter (fun c => ‖c‖ / maxCritRadius (P k) ≤ t)).map
            (fun c => -Real.log (‖c‖ / maxCritRadius (P k)))).sum + (S_in.card : ℝ) * M_mid := by
        have h1 := Multiset.sum_map_le_sum_map _ _ hterm
        have hadd : ∀ M : Multiset ℂ, (M.map (fun c => -Real.log (‖c‖ / maxCritRadius (P k)) + M_mid)).sum =
            (M.map (fun c => -Real.log (‖c‖ / maxCritRadius (P k)))).sum + (M.card : ℝ) * M_mid := fun M => by
          induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]; ring
        rw [hadd] at h1
        have hle_filt : S_tiny ≤ (criticalCopies (P k)).filter (fun c => ‖c‖ / maxCritRadius (P k) ≤ t) := by
          dsimp [S_tiny, S_in]
          rw [Multiset.filter_filter]
          exact Multiset.le_iff_count.mpr fun c => by
            rw [Multiset.count_filter, Multiset.count_filter]
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.1 h2
            · exact Nat.zero_le _
            · exact le_rfl
        have hnn_log : ∀ c ∈ (criticalCopies (P k)).filter (fun c => ‖c‖ / maxCritRadius (P k) ≤ t),
            0 ≤ -Real.log (‖c‖ / maxCritRadius (P k)) := fun c hc => by
          have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by
            have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
          have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num)
            (first_inverse_crit_ge_quarter (hnorm k) (hinv k) ((Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc).1))
          exact neg_nonneg.mpr (Real.log_nonpos (div_pos hc_pos hR_pos).le ((Multiset.mem_filter.mp hc).2.trans (by linarith)))
        have hsub_sum : (S_tiny.map (fun c => -Real.log (‖c‖ / maxCritRadius (P k)))).sum ≤
            (((criticalCopies (P k)).filter (fun c => ‖c‖ / maxCritRadius (P k) ≤ t)).map
              (fun c => -Real.log (‖c‖ / maxCritRadius (P k)))).sum := by
          obtain ⟨R', hR'⟩ := Multiset.le_iff_exists_add.mp hle_filt
          rw [hR', Multiset.map_add, Multiset.sum_add]
          have hnnR : 0 ≤ (R'.map (fun c => -Real.log (‖c‖ / maxCritRadius (P k)))).sum :=
            Multiset.sum_nonneg fun y hy => by
              rcases Multiset.mem_map.mp hy with ⟨c, hcR, rfl⟩
              exact hnn_log c (by rw [hR']; exact Multiset.mem_add.mpr (Or.inr hcR))
          linarith
        have hcard_le : (S_tiny.card : ℝ) ≤ (S_in.card : ℝ) := by exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
        nlinarith
      -- Apply `prop_3_2_uniform_integrability_tail` + `prop_3_2_radial_tail`!
      have hUI := prop_3_2_uniform_integrability_tail (d k) (hd2 k) (P k) (hnorm k) t ht0 ht12
        (fun s hs => (prop_3_2_radial_tail (d k) (hd2 k) (P k) (hnorm k) s hs).1.trans
          (prop_3_2_radial_tail (d k) (hd2 k) (P k) (hnorm k) s hs).2)
      -- Since `X = d_k * D(P_k) < 2 < d_k * t` (as `d_k > 2 / t`), BOTH `log(X / (d_k t)) < 0` and `log(X / (2 d_k t)) < 0`!
      have hX_pos : 0 < (d k : ℝ) * dualSmaleD0 (P k) := by
        have hlin := thm_1_3_linear_bound_unconditional (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)
        dsimp [dualSmaleD0]; rw [div_lt_iff₀ (by positivity)] at hlin; linarith
      have hd_gt_2t : 2 / t < (d k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hd_big
      have hdt_gt2 : 2 < (d k : ℝ) * t := (div_lt_iff₀ ht0).mp hd_gt_2t
      have hlog1_neg : Real.log ((d k : ℝ) * dualSmaleD0 (P k) / ((d k : ℝ) * t)) ≤ 0 :=
        Real.log_nonpos (div_pos hX_pos (by positivity)).le ((div_le_one (by positivity)).mpr (by linarith))
      have hlog2_neg : Real.log ((d k : ℝ) * dualSmaleD0 (P k) / ((d k : ℝ) * (2 * t))) ≤ 0 :=
        Real.log_nonpos (div_pos hX_pos (by positivity)).le ((div_le_one (by positivity)).mpr (by linarith))
      have hdr_le2 : (d k : ℝ) / ((d k - 1 : ℕ) : ℝ) ≤ 2 := by
        have hd4 : 4 < (d k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hd_big
        rw [div_le_iff₀ hn_pos, Nat.cast_sub (by have := hd2 k; omega), Nat.cast_one]; linarith
      have hlog_inv_nn : 0 ≤ Real.log (1 / t) / Real.log 2 :=
        div_nonneg (Real.log_nonneg ((one_le_div ht0).mpr (by linarith))) (Real.log_pos one_lt_two).le
      have hUI_simp : (((d k - 1 : ℕ) : ℝ)⁻¹) *
          (((criticalCopies (P k)).filter (fun c => ‖c‖ / maxCritRadius (P k) ≤ t)).map
            (fun c => -Real.log (‖c‖ / maxCritRadius (P k)))).sum ≤
          2 * (Real.sqrt (8 * t) + (Real.log (1 / t) / Real.log 2) * Real.sqrt (16 * t)) := by
        have h1 : (((d k - 1 : ℕ) : ℝ)⁻¹) * (Real.log ((d k : ℝ) * dualSmaleD0 (P k) / ((d k : ℝ) * t)) + (d k : ℝ) * Real.sqrt (8 * t)) ≤
            2 * Real.sqrt (8 * t) := by
          have ha : Real.log ((d k : ℝ) * dualSmaleD0 (P k) / ((d k : ℝ) * t)) + (d k : ℝ) * Real.sqrt (8 * t) ≤
              (d k : ℝ) * Real.sqrt (8 * t) := by linarith
          calc _ ≤ (((d k - 1 : ℕ) : ℝ)⁻¹) * ((d k : ℝ) * Real.sqrt (8 * t)) := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hn_pos.le)
            _ = ((d k : ℝ) / ((d k - 1 : ℕ) : ℝ)) * Real.sqrt (8 * t) := by ring
            _ ≤ 2 * Real.sqrt (8 * t) := mul_le_mul_of_nonneg_right hdr_le2 (Real.sqrt_nonneg _)
        have h2 : (((d k - 1 : ℕ) : ℝ)⁻¹) * (Real.log ((d k : ℝ) * dualSmaleD0 (P k) / ((d k : ℝ) * (2 * t))) + (d k : ℝ) * Real.sqrt (16 * t)) ≤
            2 * Real.sqrt (16 * t) := by
          have ha : Real.log ((d k : ℝ) * dualSmaleD0 (P k) / ((d k : ℝ) * (2 * t))) + (d k : ℝ) * Real.sqrt (16 * t) ≤
              (d k : ℝ) * Real.sqrt (16 * t) := by linarith
          calc _ ≤ (((d k - 1 : ℕ) : ℝ)⁻¹) * ((d k : ℝ) * Real.sqrt (16 * t)) := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hn_pos.le)
            _ = ((d k : ℝ) / ((d k - 1 : ℕ) : ℝ)) * Real.sqrt (16 * t) := by ring
            _ ≤ 2 * Real.sqrt (16 * t) := mul_le_mul_of_nonneg_right hdr_le2 (Real.sqrt_nonneg _)
        have h3 := mul_le_mul_of_nonneg_left h2 hlog_inv_nn
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hn_pos.le)
      rw [mul_add] at hmul
      have hfr_m : (((d k - 1 : ℕ) : ℝ)⁻¹) * ((S_in.card : ℝ) * M_mid) < ε / 4 := by
        have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * M_mid)).mp hfr_small
        linarith
      linarith
    have htot_eq : (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum =
        (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_tiny.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum +
        (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_mid.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum := by
      rw [hsplit, mul_add]
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Multiset.sum_nonneg fun y hy => by rcases Multiset.mem_map.mp hy with ⟨_, _, rfl⟩; exact abs_nonneg _))]
  exact hN k hk

/-- **Source Marginal Holomorphic Potential `L_hol` on `Metric.ball 0 1`:**
    Given a normalized positive linear functional `μ` supported on `𝕋 × {A}` (within `K_box`),
    define the source marginal `σ ψ := μ (fun p => ψ (clamp p.1))` and
    `L_hol(z) := ⟨σ (fun u => (Complex.log (1 - z / u)).re), σ (fun u => (Complex.log (1 - z / u)).im)⟩`.
    Then `L_hol` is holomorphic on `ball 0 1`, `L_hol 0 = 0`,
    `(L_hol z).re = σ (fun u => Real.log ‖1 - z / u‖)`, and
    `‖deriv L_hol 0‖ = ‖(⟨σ (fun u => (u⁻¹).re), σ (fun u => (u⁻¹).im)⟩ : ℂ)‖`! -/
theorem source_marginal_potential_holomorphic
    (C_box : ℝ) (hCbox : 1 ≤ C_box) (A : ℂ) (μ : (ℂ × ℂ → ℝ) → ℝ)
    (hadd : ∀ φ ψ, Continuous φ → Continuous ψ → (∃ M, ∀ p, |φ p| ≤ M) → (∃ M, ∀ p, |ψ p| ≤ M) →
      μ (fun p => φ p + ψ p) = μ φ + μ ψ)
    (hsmul : ∀ (r : ℝ) φ, Continuous φ → (∃ M, ∀ p, |φ p| ≤ M) → μ (fun p => r * φ p) = r * μ φ)
    (hmono : ∀ φ, Continuous φ → (∃ M, ∀ p, |φ p| ≤ M) →
      (∀ p ∈ Metric.closedBall (0 : ℂ) C_box ×ˢ Metric.closedBall (0 : ℂ) C_box, 0 ≤ φ p) → 0 ≤ μ φ)
    (hone : μ (fun _ => 1) = 1)
    (hsupp_TA : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      (∀ p ∈ Metric.closedBall (0 : ℂ) C_box ×ˢ Metric.closedBall (0 : ℂ) C_box, 0 ≤ φ p) →
      (∀ u : ℂ, ‖u‖ = 1 → φ (u, A) = 0) → μ φ = 0) :
    let clamp1 : ℂ → ℂ := fun z => ((C_box / max ‖z‖ C_box : ℝ) : ℂ) * z
    let σ : (ℂ → ℝ) → ℝ := fun ψ => μ (fun p => ψ (clamp1 p.1))
    let invSafe : ℂ → ℂ := fun u => star u / ((max (‖u‖ ^ 2) 1 : ℝ) : ℂ)
    let logSafe : ℂ → ℂ → ℂ := fun z u => Complex.log (1 - z * invSafe u)
    let L_hol : ℂ → ℂ := fun z => ⟨σ (fun u => (logSafe z u).re), σ (fun u => (logSafe z u).im)⟩
    (∀ ψ₁ ψ₂, Continuous ψ₁ → Continuous ψ₂ → σ (fun u => ψ₁ u + ψ₂ u) = σ ψ₁ + σ ψ₂) ∧
    (∀ (r : ℝ) ψ, Continuous ψ → σ (fun u => r * ψ u) = r * σ ψ) ∧
    (∀ ψ, Continuous ψ → (∀ u : ℂ, ‖u‖ = 1 → 0 ≤ ψ u) → 0 ≤ σ ψ) ∧
    σ (fun _ => 1) = 1 ∧
    (∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) → μ φ = σ (fun u => φ (u, A))) ∧
    DifferentiableOn ℂ L_hol (Metric.ball 0 1) ∧
    L_hol 0 = 0 ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, (L_hol z).re = σ (fun u => Real.log ‖1 - z * invSafe u‖)) ∧
    ‖deriv L_hol 0‖ = ‖(⟨σ (fun u => (invSafe u).re), σ (fun u => (invSafe u).im)⟩ : ℂ)‖ := by
  intro clamp1 σ invSafe logSafe L_hol
  have hCpos : 0 < C_box := by linarith
  have hclamp_cont : Continuous clamp1 :=
    (Complex.continuous_ofReal.comp (continuous_const.div (continuous_norm.max continuous_const)
      (fun z => (lt_of_lt_of_le hCpos (le_max_right ‖z‖ C_box)).ne'))).mul continuous_id
  have hclamp_in : ∀ z : ℂ, clamp1 z ∈ Metric.closedBall (0 : ℂ) C_box := fun z => by
    rw [mem_closedBall_zero_iff]; dsimp [clamp1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    by_cases h : ‖z‖ ≤ C_box
    · rw [max_eq_right h, div_self hCpos.ne', one_mul]; exact h
    · push_neg at h; rw [max_eq_left h.le, div_mul_cancel₀ _ (lt_trans hCpos h).ne']
  have hclamp_id : ∀ z : ℂ, ‖z‖ ≤ C_box → clamp1 z = z := fun z hz => by
    dsimp [clamp1]; rw [max_eq_right hz, div_self hCpos.ne', Complex.ofReal_one, one_mul]
  have hbdd_ψ : ∀ ψ : ℂ → ℝ, Continuous ψ → ∃ M : ℝ, ∀ p : ℂ × ℂ, |ψ (clamp1 p.1)| ≤ M := fun ψ hψ => by
    obtain ⟨uM, _, huM⟩ := (isCompact_closedBall (0 : ℂ) C_box).exists_isMaxOn ⟨0, mem_closedBall_self hCpos.le⟩
      (continuous_abs.comp hψ).continuousOn
    exact ⟨|ψ uM|, fun p => huM (hclamp_in p.1)⟩
  have hσ_add : ∀ ψ₁ ψ₂, Continuous ψ₁ → Continuous ψ₂ → σ (fun u => ψ₁ u + ψ₂ u) = σ ψ₁ + σ ψ₂ := fun ψ₁ ψ₂ h₁ h₂ =>
    hadd _ _ (h₁.comp (hclamp_cont.comp continuous_fst)) (h₂.comp (hclamp_cont.comp continuous_fst))
      (hbdd_ψ ψ₁ h₁) (hbdd_ψ ψ₂ h₂)
  have hσ_smul : ∀ (r : ℝ) ψ, Continuous ψ → σ (fun u => r * ψ u) = r * σ ψ := fun r ψ hψ =>
    hsmul r _ (hψ.comp (hclamp_cont.comp continuous_fst)) (hbdd_ψ ψ hψ)
  have hσ_one : σ (fun _ => 1) = 1 := hone
  have hσ_mono : ∀ ψ, Continuous ψ → (∀ u : ℂ, ‖u‖ = 1 → 0 ≤ ψ u) → 0 ≤ σ ψ := by
    intro ψ hψ hnn
    -- Split `ψ = max ψ 0 - max (-ψ) 0`; `max (-ψ) 0 ≥ 0` vanishes on `𝕋`, so `σ (max (-ψ) 0) = 0`!
    let ψneg : ℂ → ℝ := fun u => max (-ψ u) 0
    have hneg_c : Continuous ψneg := hψ.neg.max continuous_const
    have hneg0 : σ ψneg = 0 := hsupp_TA (fun p => ψneg (clamp1 p.1)) (hneg_c.comp (hclamp_cont.comp continuous_fst))
      (hbdd_ψ ψneg hneg_c) (fun p _ => le_max_right _ _) (fun u hu => by
        rw [hclamp_id u (by rw [hu]; exact hCbox)]; dsimp [ψneg]; exact max_eq_right (by linarith [hnn u hu]))
    have hpos_nn : 0 ≤ σ (fun u => ψ u + ψneg u) :=
      hmono _ ((hψ.add hneg_c).comp (hclamp_cont.comp continuous_fst)) (hbdd_ψ _ (hψ.add hneg_c))
        (fun p _ => by dsimp [ψneg]; linarith [le_max_left (-ψ (clamp1 p.1)) 0])
    rw [hσ_add ψ ψneg hψ hneg_c, hneg0, add_zero] at hpos_nn; exact hpos_nn
  have hσ_abs_le : ∀ ψ, Continuous ψ → ∀ M : ℝ, (∀ u : ℂ, ‖u‖ = 1 → |ψ u| ≤ M) → |σ ψ| ≤ M := fun ψ hψ M hM => by
    have hconst : ∀ c : ℝ, σ (fun _ => c) = c := fun c => by simpa [hσ_one] using hσ_smul c (fun _ => 1) continuous_const
    have hup : 0 ≤ σ (fun u => M + (-1 : ℝ) * ψ u) :=
      hσ_mono (fun u => M + (-1 : ℝ) * ψ u) (continuous_const.add (continuous_const.mul hψ)) (fun u hu => by linarith [(abs_le.mp (hM u hu)).2])
    have hlo : 0 ≤ σ (fun u => M + ψ u) :=
      hσ_mono (fun u => M + ψ u) (continuous_const.add hψ) (fun u hu => by linarith [(abs_le.mp (hM u hu)).1])
    rw [hσ_add (fun _ => M) (fun u => (-1 : ℝ) * ψ u) continuous_const (continuous_const.mul hψ), hconst M, hσ_smul (-1) ψ hψ] at hup
    rw [hσ_add (fun _ => M) ψ continuous_const hψ, hconst M] at hlo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hμ_eq_σ : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) → μ φ = σ (fun u => φ (u, A)) := by
    intro φ hφ hbdd
    let ψ : ℂ × ℂ → ℝ := fun p => φ p - φ (clamp1 p.1, A)
    have hψ_c : Continuous ψ := hφ.sub (hφ.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_const))
    have hψ_bdd : ∃ M : ℝ, ∀ p, |ψ p| ≤ M := by
      rcases hbdd with ⟨M, hM⟩; exact ⟨2 * M, fun p => by dsimp [ψ]; calc |φ p - φ (clamp1 p.1, A)| ≤ |φ p| + |φ (clamp1 p.1, A)| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hM p, hM (clamp1 p.1, A)]⟩
    have hpos0 : μ (fun p => max (ψ p) 0) = 0 := hsupp_TA _ (hψ_c.max continuous_const)
      (let ⟨M, hM⟩ := hψ_bdd; ⟨max M 0, fun p => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hM p) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩)
      (fun _ _ => le_max_right _ _) (fun u hu => by dsimp [ψ]; rw [hclamp_id u (by rw [hu]; exact hCbox), sub_self, max_self])
    have hneg0 : μ (fun p => max (-ψ p) 0) = 0 := hsupp_TA _ (hψ_c.neg.max continuous_const)
      (let ⟨M, hM⟩ := hψ_bdd; ⟨max M 0, fun p => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((neg_le_abs _).trans (hM p) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩)
      (fun _ _ => le_max_right _ _) (fun u hu => by dsimp [ψ]; rw [hclamp_id u (by rw [hu]; exact hCbox), sub_self, neg_zero, max_self])
    have hψ_split : ψ = fun p => max (ψ p) 0 + (-1 : ℝ) * max (-ψ p) 0 := by
      ext p; by_cases h : 0 ≤ ψ p
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · push_neg at h; rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
    have hμψ0 : μ ψ = 0 := by
      rw [hψ_split, hadd (fun p => max (ψ p) 0) (fun p => (-1 : ℝ) * max (-ψ p) 0)
        (hψ_c.max continuous_const) (continuous_const.mul (hψ_c.neg.max continuous_const))
        (let ⟨M, hM⟩ := hψ_bdd; ⟨max M 0, fun p => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hM p) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩)
        (let ⟨M, hM⟩ := hψ_bdd; ⟨max M 0, fun p => by rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg (le_max_right _ _)]; exact max_le ((neg_le_abs _).trans (hM p) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩),
        hsmul (-1) (fun p => max (-ψ p) 0) (hψ_c.neg.max continuous_const)
        (let ⟨M, hM⟩ := hψ_bdd; ⟨max M 0, fun p => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((neg_le_abs _).trans (hM p) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩),
        hpos0, hneg0]; ring
    have hφ_eq : φ = fun p => ψ p + φ (clamp1 p.1, A) := by ext p; dsimp [ψ]; ring
    conv_lhs => rw [hφ_eq]
    rw [hadd ψ (fun p => φ (clamp1 p.1, A)) hψ_c (hφ.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_const)) hψ_bdd
      (hbdd_ψ (fun u => φ (u, A)) (hφ.comp (continuous_id.prodMk continuous_const))), hμψ0, zero_add]
  -- Continuity & `‖invSafe u‖ ≤ 1` everywhere on `ℂ`!
  have hinvS_cont : Continuous invSafe :=
    Complex.conjCLE.continuous.div (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).max continuous_const))
      (fun u => Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')
  have hinvS_le1 : ∀ u : ℂ, ‖invSafe u‖ ≤ 1 := fun u => by
    dsimp [invSafe]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_trans zero_le_one (le_max_right _ _)),
      div_le_one (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
    by_cases h : ‖u‖ ≤ 1
    · exact h.trans (le_max_right _ _)
    · push_neg at h; exact (by nlinarith : ‖u‖ ≤ ‖u‖ ^ 2).trans (le_max_left _ _)
  have hre_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ u : ℂ, 0 < (1 - w * invSafe u).re := fun w hw u => by
    have h1 : ‖w * invSafe u‖ < 1 := by
      rw [norm_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hinvS_le1 u) (norm_nonneg w)) (by rw [mul_one]; exact mem_ball_zero_iff.mp hw)
    have habs := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) h1)).2
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hlogS_cont : ∀ w ∈ Metric.ball (0 : ℂ) 1, Continuous (fun u : ℂ => logSafe w u) := fun w hw => by
    rw [continuous_iff_continuousAt]; intro u
    have h_in : ContinuousAt (fun x : ℂ => 1 - w * invSafe x) u :=
      (continuous_const.sub (continuous_const.mul hinvS_cont)).continuousAt
    exact ContinuousAt.comp (f := fun x : ℂ => 1 - w * invSafe x) (g := Complex.log)
      (Complex.hasDerivAt_log (Or.inl (hre_pos w hw u))).continuousAt h_in
  -- `σ` linearity on `ℂ`-valued functions `f : ℂ → ℂ`!
  let σC : (ℂ → ℂ) → ℂ := fun f => ⟨σ (fun u => (f u).re), σ (fun u => (f u).im)⟩
  have hσC_add : ∀ f g : ℂ → ℂ, Continuous f → Continuous g → σC (fun u => f u + g u) = σC f + σC g := fun f g hf hg => by
    apply Complex.ext
    · simpa [σC] using hσ_add (fun u => (f u).re) (fun u => (g u).re) (Complex.continuous_re.comp hf) (Complex.continuous_re.comp hg)
    · simpa [σC] using hσ_add (fun u => (f u).im) (fun u => (g u).im) (Complex.continuous_im.comp hf) (Complex.continuous_im.comp hg)
  have hσC_mul_const : ∀ (c : ℂ) (f : ℂ → ℂ), Continuous f → σC (fun u => c * f u) = c * σC f := fun c f hf => by
    apply Complex.ext
    · simp only [σC, Complex.mul_re]
      have h1 := hσ_add (fun u => c.re * (f u).re) (fun u => (-c.im) * (f u).im)
        (continuous_const.mul (Complex.continuous_re.comp hf)) (continuous_const.mul (Complex.continuous_im.comp hf))
      rw [hσ_smul c.re (fun u => (f u).re) (Complex.continuous_re.comp hf),
        hσ_smul (-c.im) (fun u => (f u).im) (Complex.continuous_im.comp hf)] at h1
      have heq : (fun u => c.re * (f u).re - c.im * (f u).im) = (fun u => c.re * (f u).re + (-c.im) * (f u).im) := by ext u; ring
      rw [heq, h1]; ring
    · simp only [σC, Complex.mul_im]
      have h1 := hσ_add (fun u => c.re * (f u).im) (fun u => c.im * (f u).re)
        (continuous_const.mul (Complex.continuous_im.comp hf)) (continuous_const.mul (Complex.continuous_re.comp hf))
      rw [hσ_smul c.re (fun u => (f u).im) (Complex.continuous_im.comp hf),
        hσ_smul c.im (fun u => (f u).re) (Complex.continuous_re.comp hf)] at h1
      exact h1
  have hσC_norm_le : ∀ f : ℂ → ℂ, Continuous f → ∀ M : ℝ, 0 ≤ M → (∀ u : ℂ, ‖u‖ = 1 → ‖f u‖ ≤ M) → ‖σC f‖ ≤ 2 * M := fun f hf M hM0 hM => by
    have hre : |σ (fun u => (f u).re)| ≤ M := hσ_abs_le _ (Complex.continuous_re.comp hf) M (fun u hu => (Complex.abs_re_le_norm _).trans (hM u hu))
    have him : |σ (fun u => (f u).im)| ≤ M := hσ_abs_le _ (Complex.continuous_im.comp hf) M (fun u hu => (Complex.abs_im_le_norm _).trans (hM u hu))
    have hsq : ‖σC f‖ ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [σC]
      have h1 : σ (fun u => (f u).re) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      have h2 : σ (fun u => (f u).im) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      nlinarith
    nlinarith [norm_nonneg (σC f)]
  -- Differentiability of `L_hol` on `ball 0 1`!
  have hL_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt L_hol (σC (fun u => -invSafe u / (1 - z * invSafe u))) z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    set r_z : ℝ := (1 - ‖z‖) / 2
    have hrz0 : 0 < r_z := by dsimp [r_z]; linarith
    have hder_c : Continuous (fun u : ℂ => -invSafe u / (1 - z * invSafe u)) :=
      hinvS_cont.neg.div (continuous_const.sub (continuous_const.mul hinvS_cont))
        (fun u h0 => by have := hre_pos z hz u; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this)
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    -- On `‖h‖ < r_z`, for every `u ∈ 𝕋`:
    -- `|(log(1 - (z+h) v) - log(1 - z v)) / h - (-v / (1 - z v))| ≤ ‖h‖ / r_z ^ 2` (by 2nd-order FTC on `t ↦ log(1 - (z + t h) v)`)!
    refine Metric.mem_nhdsWithin_iff.mpr ⟨min r_z (ε * r_z ^ 2 / 4), lt_min hrz0 (by positivity), fun h hh => ?_⟩
    have hh_ne : h ≠ 0 := hh.2
    have hh_lt_rz : ‖h‖ < r_z := lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hh.1) (min_le_left _ _)
    have hh_lt_eps : ‖h‖ < ε * r_z ^ 2 / 4 := lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hh.1) (min_le_right _ _)
    have hzh_B : z + h ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; exact lt_of_le_of_lt (norm_add_le z h) (by dsimp [r_z] at hh_lt_rz; linarith)
    let diff_u : ℂ → ℂ := fun u => h⁻¹ * (logSafe (z + h) u - logSafe z u) - (-invSafe u / (1 - z * invSafe u))
    have hdiff_c : Continuous diff_u :=
      (continuous_const.mul ((hlogS_cont (z + h) hzh_B).sub (hlogS_cont z hz))).sub hder_c
    have hdiff_eq : h⁻¹ • (L_hol (z + h) - L_hol z) - σC (fun u => -invSafe u / (1 - z * invSafe u)) = σC diff_u := by
      rw [smul_eq_mul]
      change h⁻¹ * (σC (logSafe (z + h)) - σC (logSafe z)) - σC (fun u => -invSafe u / (1 - z * invSafe u)) = σC diff_u
      have h1 : σC (logSafe (z + h)) - σC (logSafe z) = σC (fun u => logSafe (z + h) u - logSafe z u) := by
        have hsub : (fun u => logSafe (z + h) u - logSafe z u) = fun u => logSafe (z + h) u + (-1 : ℂ) * logSafe z u := by ext u; ring
        rw [hsub, hσC_add (logSafe (z + h)) (fun u => (-1 : ℂ) * logSafe z u) (hlogS_cont _ hzh_B) (continuous_const.mul (hlogS_cont z hz)),
          hσC_mul_const (-1) (logSafe z) (hlogS_cont z hz)]; ring
      rw [h1, ← hσC_mul_const h⁻¹ (fun u => logSafe (z + h) u - logSafe z u) ((hlogS_cont _ hzh_B).sub (hlogS_cont z hz))]
      have hsub2 : diff_u = fun u => h⁻¹ * (logSafe (z + h) u - logSafe z u) + (-1 : ℂ) * (-invSafe u / (1 - z * invSafe u)) := by
        ext u; dsimp [diff_u]; ring
      rw [hsub2, hσC_add (fun u => h⁻¹ * (logSafe (z + h) u - logSafe z u)) (fun u => (-1 : ℂ) * (-invSafe u / (1 - z * invSafe u)))
          (continuous_const.mul ((hlogS_cont _ hzh_B).sub (hlogS_cont z hz))) (continuous_const.mul hder_c),
        hσC_mul_const (-1) (fun u => -invSafe u / (1 - z * invSafe u)) hder_c]; ring
    have hdiff_bd : ∀ u : ℂ, ‖u‖ = 1 → ‖diff_u u‖ ≤ ‖h‖ / r_z ^ 2 := fun u _ => by
      set v : ℂ := invSafe u
      have hv1 : ‖v‖ ≤ 1 := hinvS_le1 u
      have hseg_re : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < (1 - (z + (t : ℂ) * h) * v).re ∧ r_z ≤ ‖1 - (z + (t : ℂ) * h) * v‖ := fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hnorm_t : ‖(z + (t : ℂ) * h) * v‖ ≤ ‖z‖ + r_z := by
          rw [norm_mul]
          have h1 : ‖z + (t : ℂ) * h‖ ≤ ‖z‖ + r_z := by
            calc ‖z + (t : ℂ) * h‖ ≤ ‖z‖ + ‖(t : ℂ) * h‖ := norm_add_le _ _
              _ = ‖z‖ + t * ‖h‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
              _ ≤ ‖z‖ + r_z := by nlinarith [ht.2, norm_nonneg h]
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)).trans (by nlinarith [norm_nonneg z])
        refine ⟨?_, ?_⟩
        · have habs := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hnorm_t)).2
          rw [Complex.sub_re, Complex.one_re]; dsimp [r_z] at *; linarith
        · have htri := norm_sub_norm_le (1 : ℂ) ((z + (t : ℂ) * h) * v)
          rw [norm_one] at htri; dsimp [r_z] at *; linarith
      have hftc : (∫ t in (0 : ℝ)..1, (-v * h) / (1 - (z + (t : ℂ) * h) * v)) = logSafe (z + h) u - logSafe z u := by
        have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => Complex.log (1 - (z + (s : ℂ) * h) * v))
              ((-v * h) / (1 - (z + (t : ℂ) * h) * v)) t := fun t ht => by
          have h1 : HasDerivAt (fun s : ℝ => 1 - (z + (s : ℂ) * h) * v) (-v * h) t :=
            (((((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const h).const_add z).mul_const v).const_sub (1 : ℂ)).congr_deriv
              (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring)
          have h2 := (Complex.hasDerivAt_log (Or.inl (hseg_re t ht).1)).scomp t h1
          exact h2.congr_deriv (by ring)
        have hcont : ContinuousOn (fun t : ℝ => (-v * h) / (1 - (z + (t : ℂ) * h) * v)) (Set.Icc 0 1) :=
          continuousOn_const.div (continuousOn_const.sub ((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).mul continuousOn_const))
            (fun t ht h0 => by have := (hseg_re t (by rw [Set.uIcc_of_le zero_le_one]; exact ht)).1; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this)
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc zero_le_one)
        simpa [logSafe, v] using h
      have hrew : diff_u u = ∫ t in (0 : ℝ)..1, (-v / (1 - (z + (t : ℂ) * h) * v) - (-v / (1 - z * v))) := by
        dsimp [diff_u, v]; rw [← hftc, ← intervalIntegral.integral_const_mul]
        have h1 : (∫ t in (0 : ℝ)..1, h⁻¹ * ((-v * h) / (1 - (z + (t : ℂ) * h) * v))) =
            ∫ t in (0 : ℝ)..1, (-v / (1 - (z + (t : ℂ) * h) * v)) := by
          apply intervalIntegral.integral_congr; intro t _; field_simp [hh_ne]
        have hcont1 : ContinuousOn (fun t : ℝ => -v / (1 - (z + (t : ℂ) * h) * v)) (Set.Icc 0 1) :=
          continuousOn_const.div (continuousOn_const.sub ((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).mul continuousOn_const))
            (fun t ht h0 => by
              have hnz := (hseg_re t (by rw [Set.uIcc_of_le zero_le_one]; exact ht)).1
              have h0' : 1 - (z + (t : ℂ) * h) * v = 0 := h0
              rw [h0', Complex.zero_re] at hnz; exact lt_irrefl 0 hnz)
        rw [h1, intervalIntegral.integral_sub (hcont1.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const (μ := volume)),
          intervalIntegral.integral_const]; simp
      rw [hrew]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ‖h‖ / r_z ^ 2)
        (fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          have h1 := hseg_re t (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩)
          have h0 := hseg_re 0 (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
          simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
          have hd1 : 1 - (z + (t : ℂ) * h) * v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hrz0 h1.2)
          have hd0 : 1 - z * v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hrz0 h0.2)
          have halg : -v / (1 - (z + (t : ℂ) * h) * v) - -v / (1 - z * v) =
              -(v ^ 2 * ((t : ℂ) * h)) / ((1 - (z + (t : ℂ) * h) * v) * (1 - z * v)) := by
            rw [div_sub_div _ _ hd1 hd0]; congr 1; ring
          rw [halg, norm_div, norm_neg, norm_mul, norm_pow, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le, norm_mul]
          have hnum : ‖v‖ ^ 2 * (t * ‖h‖) ≤ ‖h‖ := by
            have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
            have hth : t * ‖h‖ ≤ ‖h‖ := mul_le_of_le_one_left (norm_nonneg h) ht.2
            exact (mul_le_mul_of_nonneg_right hv2 (mul_nonneg ht.1.le (norm_nonneg h))).trans (by rwa [one_mul])
          have hden : r_z ^ 2 ≤ ‖1 - (z + (t : ℂ) * h) * v‖ * ‖1 - z * v‖ := by
            rw [sq]; exact mul_le_mul h1.2 h0.2 hrz0.le (norm_nonneg _)
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans (div_le_div_of_nonneg_left (norm_nonneg h) (by positivity) hden))
    show dist (h⁻¹ • (L_hol (z + h) - L_hol z)) (σC (fun u => -invSafe u / (1 - z * invSafe u))) < ε
    rw [dist_eq_norm, hdiff_eq]
    have hnorm := hσC_norm_le diff_u hdiff_c (‖h‖ / r_z ^ 2) (by positivity) hdiff_bd
    have hlt : 2 * (‖h‖ / r_z ^ 2) < ε := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4)).mp hh_lt_eps
      rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hrz0)]; linarith [norm_nonneg h]
    linarith
  refine ⟨hσ_add, hσ_smul, hσ_mono, hσ_one, hμ_eq_σ,
    fun z hz => (hL_deriv z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp only [L_hol, logSafe, zero_mul, sub_zero, Complex.log_one, Complex.zero_re, Complex.zero_im]
    · simpa using hσ_smul 0 (fun _ => 1) continuous_const
    · simpa using hσ_smul 0 (fun _ => 1) continuous_const
  · intro z hz; change σ (fun u => (Complex.log (1 - z * invSafe u)).re) = _
    exact congrArg σ (funext fun u => Complex.log_re (1 - z * invSafe u))
  · rw [(hL_deriv 0 (mem_ball_self zero_lt_one)).deriv]
    have heq : σC (fun u => -invSafe u / (1 - 0 * invSafe u)) = -σC invSafe := by
      have h1 : (fun u => -invSafe u / (1 - 0 * invSafe u)) = fun u => (-1 : ℂ) * invSafe u := by ext u; ring
      rw [h1, hσC_mul_const (-1) invSafe hinvS_cont]; ring
    rw [heq, norm_neg]

set_option maxHeartbeats 1200000 in
/-- **L² Convergence of `d⁻¹ log |P_d'(d z)|` and Majorant Disc-Average Bound (Theorem 1.2 Step 1, line 699):**
    Under the hypotheses of Step 1 (`d_k * D(P_k) → 1`, weak convergence to `μ` supported on `𝕋 × {A}`),
    for every `t ∈ (0, 1 / 4)` and `b_k → 0`:
    `limsup_{k → ∞} (π t²)⁻¹ ∫_{ball (b_k / d_k) t} (max 0 (d_k⁻¹ log(C_M d_k) - d_k⁻¹ log ‖P_k'(d_k z)‖))² dA`
    `≤ (π t²)⁻¹ ∫_{ball 0 t} (max 0 (-(L_hol z).re))² dA`! -/
theorem deriv_log_negPart_L2_limsup
    (d : ℕ → ℕ) (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A : ℂ) (C_M : ℝ) (hCM : 0 < C_M)
    (hd2 : ∀ k, 2 ≤ d k) (hd_inf : Tendsto (fun k => (d k : ℝ)) atTop atTop)
    (hnorm : ∀ k, IsNormalized (d k) (P k))
    (hinv : ∀ k, IsFirstInverseBranch (P k) (f k) 1)
    (hD_lim : Tendsto (fun k => (d k : ℝ) * dualSmaleD0 (P k)) atTop (𝓝 1))
    (C_box : ℝ) (hCbox : 1 ≤ C_box)
    (hev_box : ∀ᶠ k in atTop, ∀ c ∈ criticalCopies (P k), ‖c / (d k : ℂ)‖ ≤ C_box ∧ ‖(P k).eval c‖ ≤ C_box)
    (μ : (ℂ × ℂ → ℝ) → ℝ)
    (hweak : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      Tendsto (fun k => (((d k - 1 : ℕ) : ℝ)⁻¹) *
        ((criticalCopies (P k)).map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum) atTop (𝓝 (μ φ)))
    (hsupp_TA : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      (∀ p ∈ Metric.closedBall (0 : ℂ) C_box ×ˢ Metric.closedBall (0 : ℂ) C_box, 0 ≤ φ p) →
      (∀ u : ℂ, ‖u‖ = 1 → φ (u, A) = 0) → μ φ = 0)
    (b_k : ℕ → ℂ) (hbk_lim : Tendsto b_k atTop (𝓝 0))
    {t : ℝ} (ht0 : 0 < t) (ht14 : t < 1 / 4) :
    let clamp1 : ℂ → ℂ := fun z => ((C_box / max ‖z‖ C_box : ℝ) : ℂ) * z
    let σ : (ℂ → ℝ) → ℝ := fun ψ => μ (fun p => ψ (clamp1 p.1))
    let invSafe : ℂ → ℂ := fun u => star u / ((max (‖u‖ ^ 2) 1 : ℝ) : ℂ)
    let H : ℂ → ℝ := fun z => σ (fun u => Real.log ‖1 - z * invSafe u‖)
    ∀ ε > 0, ∀ᶠ k in atTop,
      (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (b_k k / (d k : ℂ)) t,
        (max 0 (((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ)) -
          ((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖)) ^ 2 ≤
      ((Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) t, (max 0 (-H z)) ^ 2) + ε := by
  intro clamp1 σ invSafe H ε hε
  -- Extract inner tail vanishing (`k_in / n → 0` and `n⁻¹ ∑_{inner} |log ‖u_j‖| → 0`)!
  obtain ⟨hfrac_in, hlog_in⟩ := inner_crit_log_tail_tendsto_zero d P f A hd2 hd_inf hnorm hinv hD_lim C_box (by linarith) hev_box μ hweak hsupp_TA
  -- Set `t' := (t + 1 / 4) / 2 ∈ (t, 1 / 4)`; for large `k`, `ball (b_k / d_k) t ⊆ ball 0 t' ⊆ ball 0 (1 / 4)`!
  set t' : ℝ := (t + 1 / 4) / 2
  have ht'_gt : t < t' := by dsimp [t']; linarith
  have ht'_lt : t' < 1 / 4 := by dsimp [t']; linarith
  -- Split `d_k⁻¹ log ‖P_k'(d_k z)‖ = ((d_k - 1)/d_k) * (outer_k z + inner_k z)`:
  -- where `outer_k z := n⁻¹ ∑_{‖u‖ ≥ 1/2} log ‖1 - z / u‖` converges UNIFORMLY on `closedBall 0 t'` to `H z`!
  -- and `inner_k z := n⁻¹ ∑_{‖u‖ < 1/2} (log ‖z - u‖ - log ‖u‖)` has `∫_{ball 0 t'} (inner_k z)² dA → 0`!
  -- Let's check uniform convergence of `outer_k z` to `H z` on compact `closedBall 0 t'`!
  have hinvS_cont : Continuous invSafe :=
    Complex.conjCLE.continuous.div (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).max continuous_const))
      (fun u => Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')
  have hinvS_le1 : ∀ u : ℂ, ‖invSafe u‖ ≤ 1 := fun u => by
    dsimp [invSafe]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_trans zero_le_one (le_max_right _ _)),
      div_le_one (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
    by_cases h : ‖u‖ ≤ 1
    · exact h.trans (le_max_right _ _)
    · push_neg at h; exact (by nlinarith : ‖u‖ ≤ ‖u‖ ^ 2).trans (le_max_left _ _)
  -- Smooth cutoff `χ(u)` equal to `1` on `{‖u‖ ≥ 1 / 2}` and `0` on `{‖u‖ ≤ 1 / 4}`?
  -- Even simpler: use `u ↦ Real.log ‖1 - z * invMid u‖` where `invMid u := star u / max ‖u‖² (1/4)`!
  -- Wait: for `‖z‖ ≤ t' < 1 / 4` and `‖u‖ ≥ 1 / 2`: `invMid u = u⁻¹`, and for ALL `u ∈ ℂ`:
  -- `‖invMid u‖ ≤ 2`, so `‖z * invMid u‖ ≤ 2 * t' < 1 / 2`, so `‖1 - z * invMid u‖ ∈ [1 / 2, 3 / 2]` EVERYWHERE on `ℂ`!!
  let invMid : ℂ → ℂ := fun u => star u / ((max (‖u‖ ^ 2) (1 / 4) : ℝ) : ℂ)
  have hinvM_cont : Continuous invMid :=
    Complex.conjCLE.continuous.div (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).max continuous_const))
      (fun u => Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_right _ _)).ne')
  have hinvM_le2 : ∀ u : ℂ, ‖invMid u‖ ≤ 2 := fun u => by
    dsimp [invMid]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) (le_max_right _ _)),
      div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_right _ _))]
    by_cases h : ‖u‖ ≤ 1 / 2
    · have h1 : (1 / 4 : ℝ) ≤ max (‖u‖ ^ 2) (1 / 4) := le_max_right _ _
      linarith
    · push_neg at h; have h1 : ‖u‖ ^ 2 ≤ max (‖u‖ ^ 2) (1 / 4) := le_max_left _ _
      nlinarith
  have hinvM_eq : ∀ u : ℂ, 1 / 2 ≤ ‖u‖ → invMid u = u⁻¹ := fun u hu => by
    dsimp [invMid]
    have hsq : (1 / 4 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith
    rw [max_eq_left hsq]
    have h1 : (starRingEnd ℂ) u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hsq_ne : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [hu_ne, hsq_ne]; exact h1
  -- For EVERY `z ∈ closedBall 0 t'` and EVERY `u ∈ ℂ`, `1 / 2 ≤ ‖1 - z * invMid u‖ ≤ 3 / 2`!
  have h1m_bounds : ∀ z ∈ Metric.closedBall (0 : ℂ) t', ∀ u : ℂ, 1 / 2 ≤ ‖1 - z * invMid u‖ ∧ ‖1 - z * invMid u‖ ≤ 3 / 2 := fun z hz u => by
    have hzt : ‖z‖ ≤ t' := mem_closedBall_zero_iff.mp hz
    have hprod : ‖z * invMid u‖ ≤ 1 / 2 := by
      rw [norm_mul]; exact (mul_le_mul hzt (hinvM_le2 u) (norm_nonneg _) (by linarith)).trans (by linarith)
    exact ⟨by have := norm_sub_norm_le (1 : ℂ) (z * invMid u); rw [norm_one] at this; linarith,
           by calc ‖1 - z * invMid u‖ ≤ ‖(1 : ℂ)‖ + ‖z * invMid u‖ := norm_sub_le _ _
                _ ≤ 3 / 2 := by rw [norm_one]; linarith⟩
  -- Lipshitz bound: for `z₁, z₂ ∈ closedBall 0 t'` and `u ∈ ℂ`, `|log ‖1 - z₁ invMid u‖ - log ‖1 - z₂ invMid u‖| ≤ 4 ‖z₁ - z₂‖`!
  have hlog_lip : ∀ z₁ ∈ Metric.closedBall (0 : ℂ) t', ∀ z₂ ∈ Metric.closedBall (0 : ℂ) t', ∀ u : ℂ,
      |Real.log ‖1 - z₁ * invMid u‖ - Real.log ‖1 - z₂ * invMid u‖| ≤ 4 * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂ u
    have hb1 := h1m_bounds z₁ hz₁ u; have hb2 := h1m_bounds z₂ hz₂ u
    have hdiff_n : |‖1 - z₁ * invMid u‖ - ‖1 - z₂ * invMid u‖| ≤ 2 * ‖z₁ - z₂‖ := by
      calc |‖1 - z₁ * invMid u‖ - ‖1 - z₂ * invMid u‖|
          ≤ ‖(1 - z₁ * invMid u) - (1 - z₂ * invMid u)‖ := abs_norm_sub_norm_le _ _
        _ = ‖(z₂ - z₁) * invMid u‖ := by ring_nf
        _ = ‖z₁ - z₂‖ * ‖invMid u‖ := by rw [norm_mul, norm_sub_rev]
        _ ≤ 2 * ‖z₁ - z₂‖ := by nlinarith [hinvM_le2 u, norm_nonneg (z₁ - z₂)]
    -- For `x, y ≥ 1 / 2`, `|log x - log y| ≤ 2 * |x - y|` (from `log(b / a) ≤ b / a - 1 ≤ 2 (b - a)` for `1/2 ≤ a ≤ b`)!
    have hlog_mvt : ∀ x y : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ y → |Real.log x - Real.log y| ≤ 2 * |x - y| := fun x y hx hy => by
      wlog hxy : x ≤ y generalizing x y
      · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x hy hx (le_of_not_ge hxy)
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) hxy)), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, ← Real.log_div (by linarith) (by linarith)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y) (by linarith : 0 < x))
      have h2 : y / x - 1 = (y - x) / x := by field_simp [show x ≠ 0 by linarith]
      have h3 : (y - x) / x ≤ 2 * (y - x) := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    exact (hlog_mvt _ _ hb1.1 hb2.1).trans (by linarith)
  -- Uniform convergence on compact `closedBall 0 t'` of `F_mid k z := (d_k - 1)⁻¹ ∑_c log ‖1 - z * invMid (c / d_k)‖` to `H z`!
  let F_mid : ℕ → ℂ → ℝ := fun k z =>
    (((d k - 1 : ℕ) : ℝ)⁻¹) *
      ((criticalCopies (P k)).map (fun c => Real.log ‖1 - z * invMid (c / (d k : ℂ))‖)).sum
  have hFmid_unif : TendstoUniformlyOn F_mid H atTop (Metric.closedBall 0 t') := by
    -- Pointwise convergence at each `z ∈ closedBall 0 t'` (from `hweak` since `log ‖1 - z * invMid u‖` is continuous, bounded, and agrees with `log ‖1 - z * invSafe u‖` on `𝕋`!) + uniform 4-Lipschitz equicontinuity!
    have hpt : ∀ z ∈ Metric.closedBall (0 : ℂ) t', Tendsto (fun k => F_mid k z) atTop (𝓝 (H z)) := by
      intro z hz
      let φz : ℂ × ℂ → ℝ := fun p => Real.log ‖1 - z * invMid p.1‖
      have hφz_c : Continuous φz := by
        rw [continuous_iff_continuousAt]; intro p
        have h_in : ContinuousAt (fun q : ℂ × ℂ => ‖1 - z * invMid q.1‖) p :=
          (continuous_norm.comp (continuous_const.sub (continuous_const.mul (hinvM_cont.comp continuous_fst)))).continuousAt
        exact (Real.continuousAt_log (by linarith [(h1m_bounds z hz p.1).1])).comp h_in
      have hφz_bdd : ∃ M : ℝ, ∀ p, |φz p| ≤ M := ⟨Real.log 2, fun p => by
        have hb := h1m_bounds z hz p.1
        rw [abs_le]; constructor
        · have h1 := Real.log_le_log (by norm_num) hb.1; rw [one_div, Real.log_inv] at h1; linarith
        · exact (Real.log_le_log (by linarith) hb.2).trans (Real.log_le_log (by norm_num) (by norm_num))⟩
      have hlim := hweak φz hφz_c hφz_bdd
      -- Show `μ φz = H z` because `φz (u, A) = Real.log ‖1 - z * invSafe u‖` on `𝕋`!
      have hμ_eq : μ φz = H z := by
        -- Prove `|μ φz - H z| = 0` via `hsupp_TA` applied to `max (φz p - log ‖1 - z * invSafe (clamp1 p.1)‖) 0` and its negation!
        let ψz : ℂ × ℂ → ℝ := fun p => Real.log ‖1 - z * invSafe (clamp1 p.1)‖
        have hclamp_c : Continuous clamp1 :=
          (Complex.continuous_ofReal.comp (continuous_const.div (continuous_norm.max continuous_const)
            (fun u => (lt_of_lt_of_le (by linarith : 0 < C_box) (le_max_right ‖u‖ C_box)).ne'))).mul continuous_id
        have hψz_c : Continuous ψz := by
          rw [continuous_iff_continuousAt]; intro p
          have hpos : 0 < ‖1 - z * invSafe (clamp1 p.1)‖ := by
            have h1 : ‖z * invSafe (clamp1 p.1)‖ < 1 := by
              rw [norm_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hinvS_le1 _) (norm_nonneg z)) (by rw [mul_one]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith))
            have h2 := norm_sub_norm_le (1 : ℂ) (z * invSafe (clamp1 p.1)); rw [norm_one] at h2; linarith
          have h_in : ContinuousAt (fun q : ℂ × ℂ => ‖1 - z * invSafe (clamp1 q.1)‖) p :=
            (continuous_norm.comp (continuous_const.sub (continuous_const.mul (hinvS_cont.comp (hclamp_c.comp continuous_fst))))).continuousAt
          exact ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × ℂ => ‖1 - z * invSafe (clamp1 q.1)‖) (Real.continuousAt_log hpos.ne') h_in
        have hψz_bdd : ∃ M : ℝ, ∀ p, |ψz p| ≤ M := ⟨Real.log 2, fun p => by
          have hzt : ‖z‖ ≤ t' := mem_closedBall_zero_iff.mp hz
          have hpr : ‖z * invSafe (clamp1 p.1)‖ ≤ 1 / 2 := by
            rw [norm_mul]; exact (mul_le_mul hzt (hinvS_le1 _) (norm_nonneg _) (by linarith)).trans (by linarith)
          have hlo : 1 / 2 ≤ ‖1 - z * invSafe (clamp1 p.1)‖ := by have := norm_sub_norm_le (1 : ℂ) (z * invSafe (clamp1 p.1)); rw [norm_one] at this; linarith
          have hhi : ‖1 - z * invSafe (clamp1 p.1)‖ ≤ 2 := by calc _ ≤ ‖(1 : ℂ)‖ + ‖z * invSafe (clamp1 p.1)‖ := norm_sub_le _ _
            _ ≤ 2 := by rw [norm_one]; linarith
          rw [abs_le]; constructor
          · have := Real.log_le_log (by norm_num) hlo; rw [one_div, Real.log_inv] at this; linarith
          · exact Real.log_le_log (by linarith) hhi⟩
        have hdiff_c : Continuous (fun p => |φz p - ψz p|) := continuous_abs.comp (hφz_c.sub hψz_c)
        have hdiff_bdd : ∃ M : ℝ, ∀ p, |(|φz p - ψz p|)| ≤ M := by
          rcases hφz_bdd with ⟨M1, hM1⟩; rcases hψz_bdd with ⟨M2, hM2⟩
          exact ⟨M1 + M2, fun p => by rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hM1 p, hM2 p])⟩
        have hdiff_0 : μ (fun p => |φz p - ψz p|) = 0 := hsupp_TA _ hdiff_c hdiff_bdd (fun _ _ => abs_nonneg _) fun u hu => by
          have hcl : clamp1 u = u := by
            dsimp [clamp1]; rw [hu, max_eq_right hCbox, div_self (by linarith : C_box ≠ 0), Complex.ofReal_one, one_mul]
          have heq_inv : invMid u = invSafe u := by
            dsimp [invMid, invSafe]; rw [hu, one_pow, max_eq_left (by norm_num), max_self]
          simp [φz, ψz, hcl, heq_inv]
        have hlim_d := hweak _ hdiff_c hdiff_bdd; rw [hdiff_0] at hlim_d
        have hlim_ψ := hweak ψz hψz_c hψz_bdd
        have habs_lim : Tendsto (fun k => |F_mid k z - (((d k - 1 : ℕ) : ℝ)⁻¹) *
            ((criticalCopies (P k)).map (fun c => ψz (c / (d k : ℂ), (P k).eval c))).sum|) atTop (𝓝 |μ φz - H z|) :=
          (continuous_abs.tendsto _).comp (hlim.sub hlim_ψ)
        have hle_0 : |μ φz - H z| ≤ 0 := le_of_tendsto_of_tendsto habs_lim hlim_d (Eventually.of_forall fun k => by
          have hn_nn : (0 : ℝ) ≤ ((d k - 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
          have hrew : F_mid k z - (((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => ψz (c / (d k : ℂ), (P k).eval c))).sum =
              (((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => φz (c / (d k : ℂ), (P k).eval c) - ψz (c / (d k : ℂ), (P k).eval c))).sum := by
            dsimp [F_mid, φz]; rw [← mul_sub]; congr 1
            have hsub : ∀ M : Multiset ℂ, (M.map (fun c => Real.log ‖1 - z * invMid (c / (d k : ℂ))‖ - ψz (c / (d k : ℂ), (P k).eval c))).sum =
                (M.map (fun c => Real.log ‖1 - z * invMid (c / (d k : ℂ))‖)).sum - (M.map (fun c => ψz (c / (d k : ℂ), (P k).eval c))).sum := fun M => by
              induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
            exact (hsub _).symm
          dsimp only; rw [hrew, abs_mul, abs_of_nonneg hn_nn]
          refine mul_le_mul_of_nonneg_left ?_ hn_nn
          have habs_s : ∀ M : Multiset ℂ, |(M.map (fun c => φz (c / (d k : ℂ), (P k).eval c) - ψz (c / (d k : ℂ), (P k).eval c))).sum| ≤
              (M.map (fun c => |φz (c / (d k : ℂ), (P k).eval c) - ψz (c / (d k : ℂ), (P k).eval c)|)).sum := fun M => by
            induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (abs_add_le _ _).trans (by linarith)
          exact habs_s _)
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle_0)
      rwa [hμ_eq] at hlim
    -- 4-Lipschitz equicontinuity of `F_mid k` and `H` on compact `closedBall 0 t'` upgrades pointwise to uniform!
    have hFmid_lip : ∀ k, ∀ z₁ ∈ Metric.closedBall (0 : ℂ) t', ∀ z₂ ∈ Metric.closedBall (0 : ℂ) t',
        |F_mid k z₁ - F_mid k z₂| ≤ 4 * ‖z₁ - z₂‖ := by
      intro k z₁ hz₁ z₂ hz₂
      have hcard : (criticalCopies (P k)).card = d k - 1 := by
        have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
        have hdeg' : (P k).derivative.natDegree = d k - 1 := by exact natDegree_derivative_eq_sub_one (hd2 k) (hnorm k).1
        dsimp [criticalCopies]; rw [(IsAlgClosed.splits (P k).derivative).natDegree_eq_card_roots.symm, hdeg']
      have hn_pos : (0 : ℝ) < ((d k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      have hrew : F_mid k z₁ - F_mid k z₂ = (((d k - 1 : ℕ) : ℝ)⁻¹) *
          ((criticalCopies (P k)).map (fun c => Real.log ‖1 - z₁ * invMid (c / (d k : ℂ))‖ - Real.log ‖1 - z₂ * invMid (c / (d k : ℂ))‖)).sum := by
        dsimp [F_mid]; rw [← mul_sub]; congr 1
        have hsub : ∀ M : Multiset ℂ, (M.map (fun c => Real.log ‖1 - z₁ * invMid (c / (d k : ℂ))‖ - Real.log ‖1 - z₂ * invMid (c / (d k : ℂ))‖)).sum =
            (M.map (fun c => Real.log ‖1 - z₁ * invMid (c / (d k : ℂ))‖)).sum - (M.map (fun c => Real.log ‖1 - z₂ * invMid (c / (d k : ℂ))‖)).sum := by
          intro M; induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]; ring
        exact (hsub _).symm
      rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hsum_le : |((criticalCopies (P k)).map (fun c => Real.log ‖1 - z₁ * invMid (c / (d k : ℂ))‖ - Real.log ‖1 - z₂ * invMid (c / (d k : ℂ))‖)).sum| ≤
          ((criticalCopies (P k)).card : ℝ) * (4 * ‖z₁ - z₂‖) := by
        have habs_s : ∀ M : Multiset ℂ, |(M.map (fun c => Real.log ‖1 - z₁ * invMid (c / (d k : ℂ))‖ - Real.log ‖1 - z₂ * invMid (c / (d k : ℂ))‖)).sum| ≤
            (M.map (fun c => |Real.log ‖1 - z₁ * invMid (c / (d k : ℂ))‖ - Real.log ‖1 - z₂ * invMid (c / (d k : ℂ))‖|)).sum := by
          intro M; induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (abs_add_le _ _).trans (by linarith)
        have hle := (habs_s (criticalCopies (P k))).trans (Multiset.sum_map_le_sum_map _ _ (s := criticalCopies (P k)) fun c _ => hlog_lip z₁ hz₁ z₂ hz₂ (c / (d k : ℂ)))
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at hle
        exact hle
      exact (mul_le_mul_of_nonneg_left (hcard ▸ hsum_le) (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])
    have hH_lip : ∀ z₁ ∈ Metric.closedBall (0 : ℂ) t', ∀ z₂ ∈ Metric.closedBall (0 : ℂ) t', |H z₁ - H z₂| ≤ 4 * ‖z₁ - z₂‖ :=
      fun z₁ hz₁ z₂ hz₂ => le_of_tendsto ((continuous_abs.tendsto _).comp ((hpt z₁ hz₁).sub (hpt z₂ hz₂)))
        (Eventually.of_forall fun k => hFmid_lip k z₁ hz₁ z₂ hz₂)
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    obtain ⟨S_fin, hS_cov⟩ := (isCompact_closedBall (0 : ℂ) t').elim_finite_subcover
      (fun z : Metric.closedBall (0 : ℂ) t' => Metric.ball z.1 (η / 12)) (fun _ => isOpen_ball)
      (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (by positivity)⟩)
    have hev_fin : ∀ᶠ k in atTop, ∀ z ∈ S_fin, |H z.1 - F_mid k z.1| < η / 3 :=
      (Filter.eventually_all_finset S_fin).mpr fun z _ =>
        (Metric.tendsto_atTop.mp (hpt z.1 z.2) (η / 3) (by positivity) |> Filter.eventually_atTop.mpr).mono fun k hk => by
          simpa [Real.dist_eq, abs_sub_comm] using hk
    filter_upwards [hev_fin] with k hk z hz
    rcases mem_iUnion₂.mp (hS_cov hz) with ⟨z₀, hz₀F, hz_b⟩
    have h1 : |H z - H z₀.1| ≤ 4 * ‖z - z₀.1‖ := hH_lip z hz z₀.1 z₀.2
    have h2 : |H z₀.1 - F_mid k z₀.1| < η / 3 := hk z₀ hz₀F
    have h3 : |F_mid k z₀.1 - F_mid k z| ≤ 4 * ‖z - z₀.1‖ := by rw [abs_sub_comm]; exact hFmid_lip k z hz z₀.1 z₀.2
    have hd : ‖z - z₀.1‖ < η / 12 := by simpa [mem_ball, dist_eq_norm] using hz_b
    rw [Real.dist_eq]
    calc |H z - F_mid k z| = |(H z - H z₀.1) + (H z₀.1 - F_mid k z₀.1) + (F_mid k z₀.1 - F_mid k z)| := by ring_nf
      _ ≤ |(H z - H z₀.1) + (H z₀.1 - F_mid k z₀.1)| + |F_mid k z₀.1 - F_mid k z| := abs_add_le _ _
      _ ≤ |H z - H z₀.1| + |H z₀.1 - F_mid k z₀.1| + |F_mid k z₀.1 - F_mid k z| := by linarith [abs_add_le (H z - H z₀.1) (H z₀.1 - F_mid k z₀.1)]
      _ < η := by linarith
  -- Now compare the integrand `g_k z := max 0 (d_k⁻¹ log(C_M d_k) - d_k⁻¹ log ‖P_k'(d_k z)‖)` with `max 0 (-H z)` in `L²(ball (b_k / d_k) t)`!
  -- Notice `|max 0 a - max 0 b| ≤ |a - b|`! And:
  -- `g_k z - max 0 (-H z) ≤ |d_k⁻¹ log(C_M d_k)| + |(d_k⁻¹ (d_k - 1)) F_mid k z - H z| + (d_k - 1)⁻¹ ∑_{‖u‖<1/2} (|log ‖1 - z invMid u‖| + |log ‖z - u‖| + |log ‖u‖|)`!
  -- Even cleaner: write `|g_k z - max 0 (-H z)| ≤ α_k + E_k z` where `α_k → 0` (uniform constant!) and
  -- `E_k z := (d_k - 1)⁻¹ ∑_{‖c/d_k‖ < 1/2} |Real.log ‖z - c / d_k‖|`!
  -- By Cauchy–Schwarz (`(∑_{i=1}^m a_i)² ≤ m ∑ a_i²`) + `integral_ball_log_sub_sq_le`:
  -- `∫_{ball 0 t'} (E_k z)² dA ≤ (k_in / n)² * (Real.pi / 2) → 0`!!
  have hH_cont : ContinuousOn H (Metric.closedBall 0 t') :=
    hFmid_unif.continuousOn ((Eventually.of_forall fun k => by
      have h1 : ∀ M : Multiset ℂ, ContinuousOn (fun z => (M.map (fun c => Real.log ‖1 - z * invMid (c / (d k : ℂ))‖)).sum) (Metric.closedBall 0 t') := fun M => by
        induction M using Multiset.induction_on with
        | empty => simp [continuousOn_const]
        | cons c s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          refine (ContinuousOn.comp (g := fun r : ℝ => Real.log r) (f := fun z : ℂ => ‖1 - z * invMid (c / (d k : ℂ))‖)
            (s := Metric.closedBall 0 t') (t := {r : ℝ | 0 < r})
            (fun r hr => (Real.continuousAt_log (Set.mem_setOf.mp hr).ne').continuousWithinAt)
            (continuous_norm.comp (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn
            (fun z hz => by change 0 < ‖1 - z * invMid (c / (d k : ℂ))‖; linarith [(h1m_bounds z hz (c / (d k : ℂ))).1])).add ih
      exact continuousOn_const.mul (h1 _)).frequently)
  obtain ⟨zH, _, hzH⟩ := (isCompact_closedBall (0 : ℂ) t').exists_isMaxOn (nonempty_closedBall.mpr (by linarith))
    (continuous_abs.comp_continuousOn hH_cont)
  let M_H : ℝ := max |H zH| 1
  have hMH_pos : 0 < M_H := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Continuity of `z₀ ↦ ∫_{ball z₀ t} (max 0 (-H z))² dA` at `z₀ = 0` (`ball (b_k / d_k) t` symmetric difference with `ball 0 t` has measure `→ 0`)!
  have hvol_symm : ∀ᶠ k in atTop,
      (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (max 0 (-H z)) ^ 2 ≤
      ((Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) t, (max 0 (-H z)) ^ 2) + ε / 2 := by
    -- Pick `r_s > 0` (`r_s < t' - t`) so `M_H² * ((t + r_s)² - t²) / t² < ε / 2`; when `‖b_k / d_k‖ < r_s`, `ball (b_k / d_k) t ⊆ ball 0 (t + r_s)`!
    have hlim_rs : Tendsto (fun r : ℝ => M_H ^ 2 * ((t + r) ^ 2 - t ^ 2) / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => M_H ^ 2 * ((t + r) ^ 2 - t ^ 2) / t ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨r_s, hrs0, hrs_lt, hrs_small⟩ : ∃ r_s : ℝ, 0 < r_s ∧ r_s < t' - t ∧
        M_H ^ 2 * ((t + r_s) ^ 2 - t ^ 2) / t ^ 2 < ε / 2 := by
      obtain ⟨r, h1, h2⟩ := ((hlim_rs.eventually (Iio_mem_nhds (half_pos hε))).and (Ioo_mem_nhdsGT (sub_pos.mpr ht'_gt))).exists
      exact ⟨r, h2.1, h2.2, h1⟩
    have hbd_lim : Tendsto (fun k => b_k k / (d k : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 := ((continuous_norm.tendsto 0).comp hbk_lim).div_atTop hd_inf
      exact h2.congr fun k => by simp [norm_div, Complex.norm_natCast]
    filter_upwards [hbd_lim.eventually (Metric.ball_mem_nhds (0 : ℂ) hrs0)] with k hk
    have hsub1 : Metric.ball (b_k k / (d k : ℂ)) t ⊆ Metric.ball (0 : ℂ) (t + r_s) := fun z hz => by
      rw [mem_ball_zero_iff]
      have h1 : ‖z - b_k k / (d k : ℂ)‖ < t := by simpa [mem_ball, dist_eq_norm] using hz
      have h2 : ‖b_k k / (d k : ℂ)‖ < r_s := mem_ball_zero_iff.mp hk
      calc ‖z‖ = ‖(z - b_k k / (d k : ℂ)) + b_k k / (d k : ℂ)‖ := by ring_nf
        _ ≤ ‖z - b_k k / (d k : ℂ)‖ + ‖b_k k / (d k : ℂ)‖ := norm_add_le _ _
        _ < t + r_s := by linarith
    have hmax_negH_c : ContinuousOn (fun z => max 0 (-H z)) (Metric.closedBall 0 t') :=
      fun z hz => Filter.Tendsto.max continuousWithinAt_const (hH_cont.neg z hz)
    have hint_big : IntegrableOn (fun z => (max 0 (-H z)) ^ 2) (Metric.ball (0 : ℂ) (t + r_s)) volume :=
      (hmax_negH_c.pow 2).mono (closedBall_subset_closedBall (by linarith)) |>.integrableOn_compact
        (isCompact_closedBall 0 (t + r_s)) |>.mono_set ball_subset_closedBall
    have hmono1 : (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (max 0 (-H z)) ^ 2) ≤
        ∫ z in Metric.ball (0 : ℂ) (t + r_s), (max 0 (-H z)) ^ 2 :=
      setIntegral_mono_set hint_big (Eventually.of_forall fun _ => sq_nonneg _) hsub1.eventuallyLE
    have hsplit : (∫ z in Metric.ball (0 : ℂ) (t + r_s), (max 0 (-H z)) ^ 2) =
        (∫ z in Metric.ball (0 : ℂ) t, (max 0 (-H z)) ^ 2) +
        (∫ z in Metric.ball (0 : ℂ) (t + r_s) \ Metric.ball (0 : ℂ) t, (max 0 (-H z)) ^ 2) := by
      have hunion : Metric.ball (0 : ℂ) t ∪ (Metric.ball (0 : ℂ) (t + r_s) \ Metric.ball (0 : ℂ) t) = Metric.ball (0 : ℂ) (t + r_s) :=
        Set.union_diff_cancel (Metric.ball_subset_ball (by linarith))
      conv_lhs => rw [← hunion]
      exact setIntegral_union disjoint_sdiff_self_right (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
        (hint_big.mono_set (Metric.ball_subset_ball (by linarith))) (hint_big.mono_set diff_subset)
    have hdiff_le : (∫ z in Metric.ball (0 : ℂ) (t + r_s) \ Metric.ball (0 : ℂ) t, (max 0 (-H z)) ^ 2) ≤
        (Real.pi * ((t + r_s) ^ 2 - t ^ 2)) * M_H ^ 2 := by
      have hconst_int : IntegrableOn (fun _ : ℂ => M_H ^ 2) (Metric.ball (0 : ℂ) (t + r_s) \ Metric.ball (0 : ℂ) t) volume :=
        integrableOn_const ((measure_mono diff_subset).trans_lt (by rw [Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)).ne
      have h1 := setIntegral_mono_on (hint_big.mono_set diff_subset) hconst_int (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
        (fun z hz => by
          have hz_cb : z ∈ Metric.closedBall (0 : ℂ) t' := ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz.1)
          have hle : max 0 (-H z) ≤ M_H := max_le hMH_pos.le ((neg_le_abs _).trans ((hzH hz_cb).trans (le_max_left _ _)))
          exact pow_le_pow_left₀ (le_max_left _ _) hle 2)
      rw [setIntegral_const, smul_eq_mul] at h1
      have hvol : volume.real (Metric.ball (0 : ℂ) (t + r_s) \ Metric.ball (0 : ℂ) t) = Real.pi * ((t + r_s) ^ 2 - t ^ 2) := by
        rw [Measure.real, measure_diff (Metric.ball_subset_ball (by linarith)) isOpen_ball.nullMeasurableSet
          (by rw [Complex.volume_ball]; exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne),
          ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball (by linarith)))
            (by rw [Complex.volume_ball]; exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne),
          Complex.volume_ball, Complex.volume_ball,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith), ENNReal.coe_toReal, NNReal.coe_real_pi,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
        ring
      rw [hvol] at h1; exact h1
    have hmul := mul_le_mul_of_nonneg_left (hmono1.trans (hsplit.le.trans (add_le_add le_rfl hdiff_le)))
      (inv_nonneg.mpr (by positivity : 0 ≤ Real.pi * t ^ 2))
    rw [mul_add] at hmul
    have hrew : (Real.pi * t ^ 2)⁻¹ * (Real.pi * ((t + r_s) ^ 2 - t ^ 2) * M_H ^ 2) =
        M_H ^ 2 * ((t + r_s) ^ 2 - t ^ 2) / t ^ 2 := by field_simp [Real.pi_pos.ne', ht0.ne']
    rw [hrew] at hmul; linarith
  -- Now prove `L²` difference `(π t²)⁻¹ ∫_{ball (b_k / d_k) t} ((g_k z)² - (max 0 (-H z))²) dA ≤ ε / 2` eventually!
  -- Using `a² - b² ≤ 2 b |a - b| + (a - b)² ≤ (ε / 4) * (b² / M_H² + 1) + ...`, OR simpler:
  -- For `a, b ≥ 0` and any `η > 0`: `a² ≤ (1 + η) b² + (1 + 1 / η) (a - b)²`!
  -- Take `η := ε / (4 * M_H²)`! Then `(1 + η) b² = b² + η b² ≤ b² + ε / 4` (since `b ≤ M_H`!),
  -- and we ONLY need `(1 + 1 / η) * (π t²)⁻¹ * ∫_{ball (b_k / d_k) t} (a - b)² dA ≤ ε / 4`!!
  -- THAT'S SO CLEAN! ZERO CAUCHY-SCHWARZ ON INTEGRALS NEEDED — JUST `(a)² ≤ (1 + η) b² + (1 + 1/η) (a - b)²`!!
  set η_q : ℝ := ε / (4 * M_H ^ 2)
  have hηq_pos : 0 < η_q := by dsimp [η_q]; positivity
  set C_q : ℝ := 1 + 1 / η_q
  have hCq_pos : 0 < C_q := by dsimp [C_q]; positivity
  -- Show `(π t²)⁻¹ * ∫_{ball (b_k / d_k) t} (g_k z - max 0 (-H z))² dA < ε / (4 * C_q)` eventually!
  have hlog_CM : Tendsto (fun k => ((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun k => (C_M + 2) / Real.sqrt (d k : ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hd_inf))
    · filter_upwards [hd_inf.eventually (Filter.eventually_gt_atTop (1 / C_M))] with k hk
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Real.log_nonneg (by have := (div_lt_iff₀ hCM).mp hk; linarith))
    · filter_upwards [hd_inf.eventually (Filter.eventually_gt_atTop (max (1 / C_M) 1))] with k hk
      have hd1 : 1 < (d k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
      have hCMd : 1 < C_M * (d k : ℝ) := by have := (div_lt_iff₀ hCM).mp (lt_of_le_of_lt (le_max_left _ _) hk); linarith
      have hlog_le : Real.log (C_M * (d k : ℝ)) ≤ (C_M + 2) * Real.sqrt (d k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hCM
        have h2 : Real.log (d k : ℝ) ≤ 2 * Real.sqrt (d k : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (d k : ℝ)))
          rw [Real.log_sqrt (by linarith)] at this; linarith
        rw [Real.log_mul hCM.ne' (by linarith)]
        have hrt1 : 1 ≤ Real.sqrt (d k : ℝ) := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
        nlinarith
      rw [← div_eq_inv_mul, div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
      have hsq : Real.sqrt (d k : ℝ) * Real.sqrt (d k : ℝ) = (d k : ℝ) := Real.mul_self_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg (d k : ℝ)]
  have hdr_lim : Tendsto (fun k => ((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k => 1 - (d k : ℝ)⁻¹) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hd_inf)
    rw [sub_zero] at h1
    exact h1.congr fun k => by
      have hd_p : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      rw [Nat.cast_sub (by have := hd2 k; omega), Nat.cast_one]; field_simp [hd_p.ne']
  have hbd_lim : Tendsto (fun k => b_k k / (d k : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := ((continuous_norm.tendsto 0).comp hbk_lim).div_atTop hd_inf
    exact h2.congr fun k => by simp [norm_div, Complex.norm_natCast]
  set δ_L2 : ℝ := Real.sqrt (ε / (16 * C_q))
  have hδL2_pos : 0 < δ_L2 := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [hvol_symm,
    hbd_lim.eventually (Metric.ball_mem_nhds (0 : ℂ) (sub_pos.mpr ht'_gt)),
    hlog_CM.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < δ_L2 / 4)),
    Metric.tendstoUniformlyOn_iff.mp hFmid_unif (δ_L2 / 8) (by positivity),
    hdr_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) (by positivity : (0 : ℝ) < δ_L2 / (8 * (M_H + 1)))),
    hfrac_in.eventually (Iio_mem_nhds (lt_min (by positivity : (0 : ℝ) < δ_L2 / (4 * (Real.log 2 + 1))) (Real.sqrt_pos.mpr (by positivity : 0 < ε * t ^ 2 / (8 * C_q))))),
    hlog_in.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ_L2 / 4))] with k hvs hbk_sub hCM_s hFmid_s hdr_s hfr_s hlog_s
  have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
  have hn_pos : (0 : ℝ) < ((d k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
  have hball_sub_t' : Metric.ball (b_k k / (d k : ℂ)) t ⊆ Metric.ball (0 : ℂ) t' := fun z hz => by
    rw [mem_ball_zero_iff]
    have h1 : ‖z - b_k k / (d k : ℂ)‖ < t := by simpa [mem_ball, dist_eq_norm] using hz
    have h2 : ‖b_k k / (d k : ℂ)‖ < t' - t := mem_ball_zero_iff.mp hbk_sub
    calc ‖z‖ = ‖(z - b_k k / (d k : ℂ)) + b_k k / (d k : ℂ)‖ := by ring_nf
      _ ≤ ‖z - b_k k / (d k : ℂ)‖ + ‖b_k k / (d k : ℂ)‖ := norm_add_le _ _
      _ < t' := by linarith
  -- Express `log ‖P_k'(d_k z)‖ = ∑_{c ∈ criticalCopies (P k)} log ‖1 - z / (c / d_k)‖` for `P_k'(d_k z) ≠ 0`!
  have hP'_fac : ∀ z : ℂ, (P k).derivative.eval ((d k : ℂ) * z) ≠ 0 →
      Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖ =
        ((criticalCopies (P k)).map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum := by
    intro z hnz
    have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hnz; exact hnz rfl
    have hsp : (P k).derivative.Splits := IsAlgClosed.splits _
    have hpeq := hsp.eq_prod_roots
    have hprod_z := congrArg (fun q : ℂ[X] => q.eval ((d k : ℂ) * z)) hpeq
    have hprod_0 := congrArg (fun q : ℂ[X] => q.eval 0) hpeq
    rw [(hnorm k).2.2] at hprod_0
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
      Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, zero_sub] at hprod_z hprod_0
    have hlc_ne : (P k).derivative.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP'_ne
    have hc_ne0 : ∀ c ∈ criticalCopies (P k), c ≠ 0 := fun c hc h0 => by
      have h0mem : (0 : ℂ) ∈ ((P k).derivative.roots.map (fun a => -a)) := Multiset.mem_map.mpr ⟨c, hc, by simp [h0]⟩
      rw [Multiset.prod_eq_zero h0mem, mul_zero] at hprod_0; exact one_ne_zero hprod_0
    have hprod_eq : (P k).derivative.eval ((d k : ℂ) * z) =
        ((criticalCopies (P k)).map (fun c => 1 - z / (c / (d k : ℂ)))).prod := by
      have hratio : ((P k).derivative.roots.map (fun c => (d k : ℂ) * z - c)).prod =
          ((P k).derivative.roots.map (fun c => -c)).prod *
          ((P k).derivative.roots.map (fun c => 1 - z / (c / (d k : ℂ)))).prod := by
        have hind : ∀ M : Multiset ℂ, (∀ c ∈ M, c ≠ 0) →
            (M.map (fun c => (d k : ℂ) * z - c)).prod =
            (M.map (fun c => -c)).prod * (M.map (fun c => 1 - z / (c / (d k : ℂ)))).prod := fun M hM => by
          induction M using Multiset.induction_on with
          | empty => simp
          | cons c s ih =>
            have hcne := hM c (Multiset.mem_cons_self c s)
            have hdc_ne : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd2 k; omega)
            simp only [Multiset.map_cons, Multiset.prod_cons, ih (fun c' hc' => hM c' (Multiset.mem_cons_of_mem hc'))]
            have hfac : (d k : ℂ) * z - c = (-c) * (1 - z / (c / (d k : ℂ))) := by field_simp [hcne, hdc_ne]; ring
            rw [hfac]; ring
        exact hind _ hc_ne0
      rw [hprod_z, hratio, ← mul_assoc, ← hprod_0, one_mul]; rfl
    rw [hprod_eq]
    have hlog_p : ∀ M : Multiset ℂ, (∀ c ∈ M, 1 - z / (c / (d k : ℂ)) ≠ 0) →
        Real.log ‖(M.map (fun c => 1 - z / (c / (d k : ℂ)))).prod‖ =
        (M.map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum := fun M hM => by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons c s ih =>
        have h1 : ‖1 - z / (c / (d k : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (hM c (Multiset.mem_cons_self c s))
        have h2 : ‖(s.map (fun x => 1 - z / (x / (d k : ℂ)))).prod‖ ≠ 0 := norm_ne_zero_iff.mpr (by
          intro h0; rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨x, hx, hx0⟩
          exact hM x (Multiset.mem_cons_of_mem hx) hx0)
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul, Real.log_mul h1 h2,
          ih (fun c' hc' => hM c' (Multiset.mem_cons_of_mem hc'))]
    exact hlog_p _ fun c hc h0 => by
      have : (0 : ℂ) ∈ ((criticalCopies (P k)).map (fun x => 1 - z / (x / (d k : ℂ)))) := Multiset.mem_map.mpr ⟨c, hc, h0⟩
      rw [Multiset.prod_eq_zero this] at hprod_eq; exact hnz hprod_eq
  -- Set `S_in := (criticalCopies (P k)).filter (fun c => ‖c / d_k‖ < 1 / 2)` and `E_k z := n⁻¹ ∑_{c ∈ S_in} |Real.log ‖z - c / d_k‖|`!
  set S_in := (criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ < 1 / 2)
  let E_k : ℂ → ℝ := fun z => (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum
  let g_k : ℂ → ℝ := fun z =>
    max 0 (((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ)) - ((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖)
  -- Pointwise bound on `ball (b_k / d_k) t \ {P_k'(d_k z) = 0}`: `|g_k z - max 0 (-H z)| ≤ δ_L2 + E_k z`!
  have hpt_diff : ∀ z ∈ Metric.ball (b_k k / (d k : ℂ)) t, (P k).derivative.eval ((d k : ℂ) * z) ≠ 0 →
      |g_k z - max 0 (-H z)| ≤ δ_L2 + E_k z := by
    intro z hz hnz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) t' := ball_subset_closedBall (hball_sub_t' hz)
    have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
      by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left (le_of_not_ge hb), sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left (le_of_not_ge ha), max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left (le_of_not_ge ha), max_eq_left (le_of_not_ge hb), sub_self, abs_zero]; exact abs_nonneg _
    -- Compare `d_k⁻¹ log ‖P_k'(d_k z)‖` with `H z`!
    have hdiff_H : |((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖ - H z| ≤ 3 * δ_L2 / 4 + E_k z := by
      rw [hP'_fac z hnz]
      have hfac_d : ((d k : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum =
          (((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) *
          ((((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum) := by
        field_simp [hd_pos.ne', hn_pos.ne']
      rw [hfac_d]
      -- Difference between `n⁻¹ ∑ log ‖1 - z / u‖` and `F_mid k z = n⁻¹ ∑ log ‖1 - z invMid u‖` comes ONLY from `S_in`!
      have hdiff_mid : |(((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum - F_mid k z| ≤
          δ_L2 / 2 + E_k z := by
        have hpart := (Multiset.filter_add_not (fun c => ‖c / (d k : ℂ)‖ < 1 / 2) (criticalCopies (P k))).symm
        have hout_eq : (((criticalCopies (P k)).filter (fun c => ¬ ‖c / (d k : ℂ)‖ < 1 / 2)).map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum =
            (((criticalCopies (P k)).filter (fun c => ¬ ‖c / (d k : ℂ)‖ < 1 / 2)).map (fun c => Real.log ‖1 - z * invMid (c / (d k : ℂ))‖)).sum := by
          congr 1; apply Multiset.map_congr rfl; intro c hc
          rw [hinvM_eq _ (not_lt.mp (Multiset.mem_filter.mp hc).2), div_eq_mul_inv]
        have hrew_sub : (((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum - F_mid k z =
            (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum -
            (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.map (fun c => Real.log ‖1 - z * invMid (c / (d k : ℂ))‖)).sum := by
          dsimp [F_mid, S_in]; conv_lhs => rw [hpart, Multiset.map_add, Multiset.sum_add, Multiset.map_add, Multiset.sum_add, hout_eq]
          ring
        rw [hrew_sub]
        have h1 : |(((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.map (fun c => Real.log ‖1 - z * invMid (c / (d k : ℂ))‖)).sum| ≤ δ_L2 / 4 := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          have habs_s : ∀ M : Multiset ℂ, |(M.map (fun c => Real.log ‖1 - z * invMid (c / (d k : ℂ))‖)).sum| ≤
              (M.map (fun c => |Real.log ‖1 - z * invMid (c / (d k : ℂ))‖|)).sum := fun M => by
            induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (abs_add_le _ _).trans (by linarith)
          have hterm : ∀ c ∈ S_in, |Real.log ‖1 - z * invMid (c / (d k : ℂ))‖| ≤ Real.log 2 := fun c _ => by
            have hb := h1m_bounds z hz_cb (c / (d k : ℂ)); rw [abs_le]
            exact ⟨by have := Real.log_le_log (by norm_num) hb.1; rw [one_div, Real.log_inv] at this; linarith,
                   (Real.log_le_log (by linarith) hb.2).trans (Real.log_le_log (by norm_num) (by norm_num))⟩
          have hle := (habs_s S_in).trans (Multiset.sum_map_le_sum_map _ _ hterm)
          rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at hle
          have hfr1 : (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.card : ℝ) < δ_L2 / (4 * (Real.log 2 + 1)) :=
            lt_of_lt_of_le hfr_s (min_le_left _ _)
          have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
          have h2 : (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.card : ℝ) * (Real.log 2 + 1) < δ_L2 / 4 := by
            have := (lt_div_iff₀ (by positivity : 0 < 4 * (Real.log 2 + 1))).mp hfr1; linarith
          nlinarith [Real.log_pos one_lt_two]
        have h2 : |(((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum| ≤ δ_L2 / 4 + E_k z := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          have habs_s : ∀ M : Multiset ℂ, |(M.map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum| ≤
              (M.map (fun c => |Real.log ‖1 - z / (c / (d k : ℂ))‖|)).sum := fun M => by
            induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (abs_add_le _ _).trans (by linarith)
          have hterm : ∀ c ∈ S_in, |Real.log ‖1 - z / (c / (d k : ℂ))‖| ≤ |Real.log ‖z - c / (d k : ℂ)‖| + |Real.log ‖c / (d k : ℂ)‖| := fun c hc => by
            have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
            have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num)
              (first_inverse_crit_ge_quarter (hnorm k) (hinv k) ((Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc).1))
            have hcd_ne : c / (d k : ℂ) ≠ 0 := div_ne_zero (norm_pos_iff.mp hc_pos) (Nat.cast_ne_zero.mpr (by have := hd2 k; omega))
            have hzu_ne : z - c / (d k : ℂ) ≠ 0 := fun h0 => by
              have hzeq : (d k : ℂ) * z = c := by
                have := sub_eq_zero.mp h0; rw [this, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by have := hd2 k; omega))]
              rw [hzeq] at hnz
              exact hnz ((Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc).1)
            have hrew : ‖1 - z / (c / (d k : ℂ))‖ = ‖z - c / (d k : ℂ)‖ / ‖c / (d k : ℂ)‖ := by
              have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
              have hd_cne : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd2 k; omega)
              have : 1 - z / (c / (d k : ℂ)) = -(z - c / (d k : ℂ)) / (c / (d k : ℂ)) := by field_simp [hc_ne, hd_cne]; ring
              rw [this, norm_div, norm_neg]
            rw [hrew, Real.log_div (norm_ne_zero_iff.mpr hzu_ne) (norm_ne_zero_iff.mpr hcd_ne)]
            exact abs_sub _ _
          have hle := (habs_s S_in).trans (Multiset.sum_map_le_sum_map _ _ hterm)
          have hadd_m : ∀ M : Multiset ℂ, (M.map (fun c => |Real.log ‖z - c / (d k : ℂ)‖| + |Real.log ‖c / (d k : ℂ)‖|)).sum =
              (M.map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum + (M.map (fun c => |Real.log ‖c / (d k : ℂ)‖|)).sum := fun M => by
            induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]; ring
          rw [hadd_m] at hle
          have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
          rw [mul_add] at hmul; dsimp [E_k]; linarith
        exact (abs_sub _ _).trans (by linarith)
      have hdr_le1 : ((d k - 1 : ℕ) : ℝ) / (d k : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; exact_mod_cast Nat.sub_le (d k) 1
      have hFmid_close : |F_mid k z - H z| < δ_L2 / 8 := by simpa [Real.dist_eq, abs_sub_comm] using hFmid_s z hz_cb
      have hdr_close : |((d k - 1 : ℕ) : ℝ) / (d k : ℝ) - 1| < δ_L2 / (8 * (M_H + 1)) := by simpa [Real.dist_eq] using hdr_s
      have hH_le : |H z| ≤ M_H := (hzH hz_cb).trans (le_max_left _ _)
      have hterm_dr : |(((d k - 1 : ℕ) : ℝ) / (d k : ℝ) - 1) * H z| < δ_L2 / 8 := by
        rw [abs_mul]
        have h1 : |((d k - 1 : ℕ) : ℝ) / (d k : ℝ) - 1| * (M_H + 1) < δ_L2 / 8 := by
          have := (lt_div_iff₀ (by positivity : 0 < 8 * (M_H + 1))).mp hdr_close; linarith
        nlinarith [abs_nonneg (((d k - 1 : ℕ) : ℝ) / (d k : ℝ) - 1)]
      set S_tot : ℝ := (((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => Real.log ‖1 - z / (c / (d k : ℂ))‖)).sum
      have hsplit3 : (((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * S_tot - H z =
          (((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * (S_tot - F_mid k z) +
          (((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * (F_mid k z - H z) +
          (((d k - 1 : ℕ) : ℝ) / (d k : ℝ) - 1) * H z := by ring
      rw [hsplit3]
      have h1 : |(((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * (S_tot - F_mid k z)| ≤ δ_L2 / 2 + E_k z := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right hdr_le1 (abs_nonneg _)).trans (by rw [one_mul]; exact hdiff_mid)
      have h2 : |(((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * (F_mid k z - H z)| ≤ δ_L2 / 8 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right hdr_le1 (abs_nonneg _)).trans (by rw [one_mul]; exact hFmid_close.le)
      calc _ ≤ |(((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * (S_tot - F_mid k z) + (((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * (F_mid k z - H z)| +
               |(((d k - 1 : ℕ) : ℝ) / (d k : ℝ) - 1) * H z| := abs_add_le _ _
        _ ≤ |(((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * (S_tot - F_mid k z)| + |(((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * (F_mid k z - H z)| +
            |(((d k - 1 : ℕ) : ℝ) / (d k : ℝ) - 1) * H z| := by linarith [abs_add_le ((((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * (S_tot - F_mid k z)) ((((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) * (F_mid k z - H z))]
        _ ≤ 3 * δ_L2 / 4 + E_k z := by linarith
    have hCM_abs : |((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ))| < δ_L2 / 4 := by simpa [Real.dist_eq] using hCM_s
    refine (hmax_lip _ _).trans ?_
    have hrew : ((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ)) - ((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖ - (-H z) =
        ((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ)) - (((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖ - H z) := by ring
    rw [hrew]
    exact (abs_sub _ _).trans (by linarith)
  -- Bound `∫_{ball (b_k / d_k) t} (E_k z)² dA ≤ ((S_in.card / n)²) * (Real.pi / 2)` via Cauchy–Schwarz + `integral_ball_log_sub_sq_le`!
  have hEk_int : IntegrableOn (fun z => (E_k z) ^ 2) (Metric.ball (b_k k / (d k : ℂ)) t) volume ∧
      (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (E_k z) ^ 2) ≤
        ((((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.card : ℝ)) ^ 2 * (Real.pi / 2) := by
    -- Pointwise Cauchy–Schwarz on `S_in`: `(S_in.map f).sum ^ 2 ≤ S_in.card * (S_in.map (fun c => (f c)^2)).sum`!
    have hcs_m : ∀ (M : Multiset ℂ) (φ : ℂ → ℝ), (M.map φ).sum ^ 2 ≤ (M.card : ℝ) * (M.map (fun c => (φ c) ^ 2)).sum := fun M φ => by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
        have hsq : ∀ (S : Multiset ℂ), 2 * φ a * (S.map φ).sum ≤ (S.card : ℝ) * (φ a) ^ 2 + (S.map (fun c => (φ c) ^ 2)).sum := fun S => by
          induction S using Multiset.induction_on with
          | empty => simp
          | cons b t ih2 => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]; nlinarith [sq_nonneg (φ a - φ b)]
        nlinarith [hsq s]
    have hEk_le_sum : ∀ z : ℂ, (E_k z) ^ 2 ≤ ((((d k - 1 : ℕ) : ℝ)⁻¹) ^ 2 * (S_in.card : ℝ)) *
        (S_in.map (fun c => (Real.log ‖z - c / (d k : ℂ)‖) ^ 2)).sum := fun z => by
      dsimp [E_k]; rw [mul_pow]
      have h1 := hcs_m S_in (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)
      simp_rw [sq_abs] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (((d k - 1 : ℕ) : ℝ)⁻¹))
      linarith
    have hsum_int : ∀ (M : Multiset ℂ), (∀ c ∈ M, ‖c / (d k : ℂ)‖ < 1 / 2) →
        IntegrableOn (fun z => (M.map (fun c => (Real.log ‖z - c / (d k : ℂ)‖) ^ 2)).sum) (Metric.ball (b_k k / (d k : ℂ)) t) volume ∧
        (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (M.map (fun c => (Real.log ‖z - c / (d k : ℂ)‖) ^ 2)).sum) ≤
          (M.card : ℝ) * (Real.pi / 2) := fun M hM => by
      induction M using Multiset.induction_on with
      | empty => simp [integrableOn_zero]
      | cons c s ih =>
        have hc := integral_ball_log_sub_sq_le (hM c (Multiset.mem_cons_self c s)) (by linarith : 0 < t') (by linarith : t' ≤ 1 / 2)
        have hc_sub : IntegrableOn (fun z => (Real.log ‖z - c / (d k : ℂ)‖) ^ 2) (Metric.ball (b_k k / (d k : ℂ)) t) volume :=
          hc.1.mono_set hball_sub_t'
        have hc_le : (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (Real.log ‖z - c / (d k : ℂ)‖) ^ 2) ≤ Real.pi / 2 :=
          (setIntegral_mono_set hc.1 (Eventually.of_forall fun _ => sq_nonneg _) hball_sub_t'.eventuallyLE).trans hc.2
        obtain ⟨hs_int, hs_le⟩ := ih (fun c' hc' => hM c' (Multiset.mem_cons_of_mem hc'))
        refine ⟨(hc_sub.add hs_int).congr_fun (fun z _ => by simp only [Pi.add_apply, Multiset.map_cons, Multiset.sum_cons]) isOpen_ball.measurableSet, ?_⟩
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        rw [integral_add hc_sub hs_int]; linarith
    obtain ⟨hSi_int, hSi_le⟩ := hsum_int S_in (fun c hc => (Multiset.mem_filter.mp hc).2)
    have hEk_meas : AEStronglyMeasurable (fun z => (E_k z) ^ 2) (volume.restrict (Metric.ball (b_k k / (d k : ℂ)) t)) := by
      have hm : Measurable E_k := by
        dsimp [E_k]
        have hml : ∀ M : Multiset ℂ, Measurable (fun z : ℂ => (M.map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum) := fun M => by
          induction M using Multiset.induction_on with
          | empty => simpa using measurable_const
          | cons c s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            exact (continuous_abs.measurable.comp (Real.measurable_log.comp (continuous_norm.measurable.comp (measurable_id.sub measurable_const)))).add ih
        exact measurable_const.mul (hml S_in)
      exact (hm.pow_const 2).aestronglyMeasurable
    have hEk_i : IntegrableOn (fun z => (E_k z) ^ 2) (Metric.ball (b_k k / (d k : ℂ)) t) volume :=
      (hSi_int.const_mul _).mono' hEk_meas (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hEk_le_sum z)
    refine ⟨hEk_i, ?_⟩
    have hmono := setIntegral_mono_on hEk_i (hSi_int.const_mul _) isOpen_ball.measurableSet (fun z _ => hEk_le_sum z)
    rw [integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hSi_le (by positivity : 0 ≤ (((d k - 1 : ℕ) : ℝ)⁻¹) ^ 2 * (S_in.card : ℝ))
    have hrew : (((d k - 1 : ℕ) : ℝ)⁻¹) ^ 2 * (S_in.card : ℝ) * ((S_in.card : ℝ) * (Real.pi / 2)) =
        ((((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.card : ℝ)) ^ 2 * (Real.pi / 2) := by ring
    linarith
  -- Combine `g_k z ^ 2 ≤ (1 + η_q) (max 0 (-H z)) ^ 2 + C_q * (2 δ_L2² + 2 (E_k z)²)` a.e. on `ball (b_k / d_k) t`!
  have hgk_ae : ∀ᵐ z ∂(volume.restrict (Metric.ball (b_k k / (d k : ℂ)) t)),
      (g_k z) ^ 2 ≤ (1 + η_q) * (max 0 (-H z)) ^ 2 + C_q * (2 * δ_L2 ^ 2 + 2 * (E_k z) ^ 2) := by
    -- `{z | (P k)'(d_k z) = 0}` is finite hence measure zero!
    have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
    have hfin : {z : ℂ | (P k).derivative.eval ((d k : ℂ) * z) = 0}.Finite := by
      have hsub : {z : ℂ | (P k).derivative.eval ((d k : ℂ) * z) = 0} ⊆
          (fun c : ℂ => c / (d k : ℂ)) '' (criticalPoints (P k)) := fun z hz =>
        ⟨(d k : ℂ) * z, hz, by dsimp only; rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by have := hd2 k; omega))]⟩
      exact ((dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).1.image _).subset hsub
    have hnull : volume {z : ℂ | (P k).derivative.eval ((d k : ℂ) * z) = 0} = 0 := hfin.measure_zero volume
    have hae_nz : ∀ᵐ z ∂(volume.restrict (Metric.ball (b_k k / (d k : ℂ)) t)), (P k).derivative.eval ((d k : ℂ) * z) ≠ 0 := by
      rw [ae_restrict_iff' isOpen_ball.measurableSet]
      have h1 : ∀ᵐ z ∂volume, z ∉ {w : ℂ | (P k).derivative.eval ((d k : ℂ) * w) = 0} := by
        rw [ae_iff]; simpa using hnull
      exact h1.mono fun z hz _ => hz
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hae_nz] with z hz hnz
    have hd1 := hpt_diff z hz hnz
    -- Elementary: `a² ≤ (1 + η_q) b² + (1 + 1/η_q) (a - b)²`!
    have hquad : (g_k z) ^ 2 ≤ (1 + η_q) * (max 0 (-H z)) ^ 2 + C_q * (g_k z - max 0 (-H z)) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt η_q * max 0 (-H z) - (1 / Real.sqrt η_q) * (g_k z - max 0 (-H z))) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt η_q * Real.sqrt η_q = η_q := Real.mul_self_sqrt hηq_pos.le
      have hrt_ne : Real.sqrt η_q ≠ 0 := (Real.sqrt_pos.mpr hηq_pos).ne'
      have hexp : (Real.sqrt η_q * max 0 (-H z) - (1 / Real.sqrt η_q) * (g_k z - max 0 (-H z))) ^ 2 =
          η_q * (max 0 (-H z)) ^ 2 - 2 * max 0 (-H z) * (g_k z - max 0 (-H z)) + (1 / η_q) * (g_k z - max 0 (-H z)) ^ 2 := by
        have hsq1 : Real.sqrt η_q ^ 2 = η_q := Real.sq_sqrt hηq_pos.le
        have h1 : (Real.sqrt η_q * max 0 (-H z) - (1 / Real.sqrt η_q) * (g_k z - max 0 (-H z))) ^ 2 =
            Real.sqrt η_q ^ 2 * (max 0 (-H z)) ^ 2 - 2 * (Real.sqrt η_q * (1 / Real.sqrt η_q)) * max 0 (-H z) * (g_k z - max 0 (-H z)) +
            (1 / Real.sqrt η_q ^ 2) * (g_k z - max 0 (-H z)) ^ 2 := by ring
        rw [h1, hsq1, mul_one_div_cancel hrt_ne]; ring
      dsimp [C_q]; nlinarith [show (g_k z) ^ 2 = (max 0 (-H z)) ^ 2 + 2 * max 0 (-H z) * (g_k z - max 0 (-H z)) + (g_k z - max 0 (-H z)) ^ 2 by ring]
    have hsq2 : (g_k z - max 0 (-H z)) ^ 2 ≤ 2 * δ_L2 ^ 2 + 2 * (E_k z) ^ 2 := by
      have h1 : (g_k z - max 0 (-H z)) ^ 2 ≤ (δ_L2 + E_k z) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
      nlinarith [sq_nonneg (δ_L2 - E_k z)]
    nlinarith
  have hH_int : IntegrableOn (fun z => (max 0 (-H z)) ^ 2) (Metric.ball (b_k k / (d k : ℂ)) t) volume :=
    (((show ContinuousOn (fun z => max 0 (-H z)) (Metric.closedBall 0 t') from
      fun z hz => Filter.Tendsto.max continuousWithinAt_const (hH_cont.neg z hz)).pow 2).integrableOn_compact
      (isCompact_closedBall 0 t')).mono_set (hball_sub_t'.trans ball_subset_closedBall)
  have hconst_int : IntegrableOn (fun _ : ℂ => C_q * (2 * δ_L2 ^ 2)) (Metric.ball (b_k k / (d k : ℂ)) t) volume :=
    integrableOn_const (by rw [Complex.volume_ball]; exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne)
  have hrhs_int : IntegrableOn (fun z => (1 + η_q) * (max 0 (-H z)) ^ 2 + C_q * (2 * δ_L2 ^ 2 + 2 * (E_k z) ^ 2))
      (Metric.ball (b_k k / (d k : ℂ)) t) volume := by
    have heq : (fun z => (1 + η_q) * (max 0 (-H z)) ^ 2 + C_q * (2 * δ_L2 ^ 2 + 2 * (E_k z) ^ 2)) =
        fun z => ((1 + η_q) * (max 0 (-H z)) ^ 2 + C_q * (2 * δ_L2 ^ 2)) + (C_q * 2) * (E_k z) ^ 2 := by ext z; ring
    rw [heq]; exact ((hH_int.const_mul _).add hconst_int).add (hEk_int.1.const_mul _)
  have hgk_meas : AEStronglyMeasurable (fun z => (g_k z) ^ 2) (volume.restrict (Metric.ball (b_k k / (d k : ℂ)) t)) := by
    have hm : Measurable g_k := measurable_const.max (measurable_const.sub (measurable_const.mul
      (Real.measurable_log.comp (continuous_norm.measurable.comp ((P k).derivative.continuous.measurable.comp (measurable_const.mul measurable_id))))))
    exact (hm.pow_const 2).aestronglyMeasurable
  have hgk_int : IntegrableOn (fun z => (g_k z) ^ 2) (Metric.ball (b_k k / (d k : ℂ)) t) volume :=
    hrhs_int.mono' hgk_meas (hgk_ae.mono fun z hz => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hz)
  have hmono_int : (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (g_k z) ^ 2) ≤
      ∫ z in Metric.ball (b_k k / (d k : ℂ)) t, ((1 + η_q) * (max 0 (-H z)) ^ 2 + C_q * (2 * δ_L2 ^ 2 + 2 * (E_k z) ^ 2)) :=
    integral_mono_ae hgk_int hrhs_int hgk_ae
  have hrew_rhs : (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, ((1 + η_q) * (max 0 (-H z)) ^ 2 + C_q * (2 * δ_L2 ^ 2 + 2 * (E_k z) ^ 2))) =
      (1 + η_q) * (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (max 0 (-H z)) ^ 2) +
      Real.pi * t ^ 2 * (C_q * (2 * δ_L2 ^ 2)) +
      (C_q * 2) * (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (E_k z) ^ 2) := by
    have heq : (fun z => (1 + η_q) * (max 0 (-H z)) ^ 2 + C_q * (2 * δ_L2 ^ 2 + 2 * (E_k z) ^ 2)) =
        fun z => ((1 + η_q) * (max 0 (-H z)) ^ 2 + C_q * (2 * δ_L2 ^ 2)) + (C_q * 2) * (E_k z) ^ 2 := by ext z; ring
    have hi1 := integral_add ((hH_int.const_mul (1 + η_q)).add hconst_int) (hEk_int.1.const_mul (C_q * 2))
    have hi2 := integral_add (hH_int.const_mul (1 + η_q)) hconst_int
    dsimp only [Pi.add_apply] at hi1 hi2
    rw [heq, hi1, hi2, integral_const_mul (1 + η_q), integral_const_mul (C_q * 2), setIntegral_const, smul_eq_mul]
    have hvol : volume.real (Metric.ball (b_k k / (d k : ℂ)) t) = Real.pi * t ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal ht0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
    rw [hvol]
  rw [hrew_rhs] at hmono_int
  -- Multiply by `(Real.pi * t ^ 2)⁻¹` and collect the three `ε / 4`-type error terms!
  have hH_avg_le : (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (max 0 (-H z)) ^ 2 ≤ M_H ^ 2 := by
    have hc_int : IntegrableOn (fun _ : ℂ => M_H ^ 2) (Metric.ball (b_k k / (d k : ℂ)) t) volume :=
      integrableOn_const (by rw [Complex.volume_ball]; exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne)
    have h1 := setIntegral_mono_on hH_int hc_int isOpen_ball.measurableSet fun z hz => by
      have hle : max 0 (-H z) ≤ M_H := max_le hMH_pos.le ((neg_le_abs _).trans ((hzH (ball_subset_closedBall (hball_sub_t' hz))).trans (le_max_left _ _)))
      exact pow_le_pow_left₀ (le_max_left _ _) hle 2
    rw [setIntegral_const, smul_eq_mul] at h1
    have hvol : volume.real (Metric.ball (b_k k / (d k : ℂ)) t) = Real.pi * t ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal ht0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
    rw [hvol] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : 0 ≤ Real.pi * t ^ 2))
    rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h2
  have hterm1 : η_q * ((Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (max 0 (-H z)) ^ 2) ≤ ε / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hH_avg_le hηq_pos.le
    have h2 : η_q * M_H ^ 2 = ε / 4 := by dsimp [η_q]; field_simp [hMH_pos.ne']
    linarith
  have hterm2 : C_q * (2 * δ_L2 ^ 2) = ε / 8 := by
    dsimp [δ_L2]; rw [Real.sq_sqrt (by positivity)]; field_simp [hCq_pos.ne']; ring
  have hterm3 : (Real.pi * t ^ 2)⁻¹ * ((C_q * 2) * ∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (E_k z) ^ 2) ≤ ε / 8 := by
    have hfr2 : (((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.card : ℝ) < Real.sqrt (ε * t ^ 2 / (8 * C_q)) :=
      lt_of_lt_of_le hfr_s (min_le_right _ _)
    have hfr_sq : ((((d k - 1 : ℕ) : ℝ)⁻¹) * (S_in.card : ℝ)) ^ 2 ≤ ε * t ^ 2 / (8 * C_q) := by
      have h1 := pow_le_pow_left₀ (by positivity) hfr2.le 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have h1 := mul_le_mul_of_nonneg_left hEk_int.2 (by positivity : 0 ≤ (Real.pi * t ^ 2)⁻¹ * (C_q * 2))
    have h2 := mul_le_mul_of_nonneg_right hfr_sq (by positivity : 0 ≤ Real.pi / 2)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hrew : (Real.pi * t ^ 2)⁻¹ * (C_q * 2) * (ε * t ^ 2 / (8 * C_q) * (Real.pi / 2)) = ε / 8 := by
      field_simp [Real.pi_pos.ne', ht0.ne', hCq_pos.ne']
    linarith
  have hmul_all := mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr (by positivity : 0 ≤ Real.pi * t ^ 2))
  have hrew_all : (Real.pi * t ^ 2)⁻¹ *
      ((1 + η_q) * (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (max 0 (-H z)) ^ 2) +
       Real.pi * t ^ 2 * (C_q * (2 * δ_L2 ^ 2)) +
       (C_q * 2) * (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (E_k z) ^ 2)) =
      (Real.pi * t ^ 2)⁻¹ * (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (max 0 (-H z)) ^ 2) +
      η_q * ((Real.pi * t ^ 2)⁻¹ * (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (max 0 (-H z)) ^ 2)) +
      C_q * (2 * δ_L2 ^ 2) +
      (Real.pi * t ^ 2)⁻¹ * ((C_q * 2) * (∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (E_k z) ^ 2)) := by
    field_simp [Real.pi_pos.ne', ht0.ne']
  rw [hrew_all] at hmul_all
  change (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (b_k k / (d k : ℂ)) t, (g_k z) ^ 2 ≤ _
  linarith

/-! ### Part 3: Full Proposition 3.3 Assembly (`p_d → H⁺` Uniformly on `closedBall 0 t`) -/

set_option maxHeartbeats 1200000 in
/-- **Proposition 3.3 Assembly (`prop_3_3_p_k_tendsto_H_pos`, Theorem 1.2 Step 1, line 699):**
    Under `d_k * D(P_k) → 1`, first inverse units, `A_k → A ∈ 𝕋`, `r_k → 1`, and weak convergence
    of empirical critical laws to `μ` supported on `𝕋 × {A}`:
    for every `t ∈ (0, 1)`, `p_k z := d_k⁻¹ logPos (‖P_k(d_k z) - A_k‖ / r_k)` converges
    UNIFORMLY on `closedBall 0 t` to `max 0 (H z)`! -/
theorem prop_3_3_p_k_tendsto_H_pos
    (d : ℕ → ℕ) (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A_k : ℕ → ℂ) (r_k : ℕ → ℝ) (A : ℂ)
    (hd2 : ∀ k, 2 ≤ d k) (hd_inf : Tendsto (fun k => (d k : ℝ)) atTop atTop)
    (hnorm : ∀ k, IsNormalized (d k) (P k))
    (hinv : ∀ k, IsFirstInverseBranch (P k) (f k) 1)
    (hAk_norm : ∀ k, ‖A_k k‖ = 1) (hrk_Ioo : ∀ k, 0 < r_k k ∧ r_k k < 1) (hrk_lim : Tendsto r_k atTop (𝓝 1))
    (hD_lim : Tendsto (fun k => (d k : ℝ) * dualSmaleD0 (P k)) atTop (𝓝 1))
    (C_box : ℝ) (hCbox : 1 ≤ C_box)
    (hev_box : ∀ᶠ k in atTop, ∀ c ∈ criticalCopies (P k), ‖c / (d k : ℂ)‖ ≤ C_box ∧ ‖(P k).eval c‖ ≤ C_box)
    (μ : (ℂ × ℂ → ℝ) → ℝ)
    (hweak : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      Tendsto (fun k => (((d k - 1 : ℕ) : ℝ)⁻¹) *
        ((criticalCopies (P k)).map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum) atTop (𝓝 (μ φ)))
    (hsupp_TA : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      (∀ p ∈ Metric.closedBall (0 : ℂ) C_box ×ˢ Metric.closedBall (0 : ℂ) C_box, 0 ≤ φ p) →
      (∀ u : ℂ, ‖u‖ = 1 → φ (u, A) = 0) → μ φ = 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let clamp1 : ℂ → ℂ := fun z => ((C_box / max ‖z‖ C_box : ℝ) : ℂ) * z
    let σ : (ℂ → ℝ) → ℝ := fun ψ => μ (fun p => ψ (clamp1 p.1))
    let invSafe : ℂ → ℂ := fun u => star u / ((max (‖u‖ ^ 2) 1 : ℝ) : ℂ)
    let H : ℂ → ℝ := fun z => σ (fun u => Real.log ‖1 - z * invSafe u‖)
    TendstoUniformlyOn (fun k z => ((d k : ℝ)⁻¹) * logPos (‖(P k).eval ((d k : ℂ) * z) - A_k k‖ / r_k k))
      (fun z => max 0 (H z)) atTop (Metric.closedBall 0 t) := by
  intro clamp1 σ invSafe H
  obtain ⟨hfrac_in, hlog_in⟩ := inner_crit_log_tail_tendsto_zero d P f A hd2 hd_inf hnorm hinv hD_lim C_box (by linarith) hev_box μ hweak hsupp_TA
  -- Rescale `Q_k := rescalePoly (P k) (maxCritRadius (P k))`, with `R_k / d_k ∈ [1 / 2, C_box]` eventually!
  have hR_bounds : ∀ᶠ k in atTop, (1 / 2 : ℝ) * (d k : ℝ) ≤ maxCritRadius (P k) ∧
      maxCritRadius (P k) ≤ C_box * (d k : ℝ) ∧ maxCritValue (P k) ≤ C_box := by
    filter_upwards [hev_box, hfrac_in.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hkb hfr
    have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
    have hn_pos : (0 : ℝ) < ((d k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
    have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
    have hfin := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).1
    have hne := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).2.1
    refine ⟨?_, csSup_le (hne.image _) (by rintro _ ⟨c, hc, rfl⟩; have := (hkb c ((Polynomial.mem_roots hP'_ne).mpr hc)).1; rw [norm_div, Complex.norm_natCast, div_le_iff₀ hd_pos] at this; exact this),
      csSup_le (hne.image _) (by rintro _ ⟨c, hc, rfl⟩; exact (hkb c ((Polynomial.mem_roots hP'_ne).mpr hc)).2)⟩
    have hex : ∃ c ∈ criticalCopies (P k), 1 / 2 ≤ ‖c / (d k : ℂ)‖ := by
      by_contra hall; push_neg at hall
      have hflt : (criticalCopies (P k)).filter (fun c => ‖c / (d k : ℂ)‖ < 1 / 2) = criticalCopies (P k) := Multiset.filter_eq_self.mpr hall
      have hcard : (criticalCopies (P k)).card = d k - 1 := by
        have hdeg' : (P k).derivative.natDegree = d k - 1 := by exact natDegree_derivative_eq_sub_one (hd2 k) (hnorm k).1
        dsimp [criticalCopies]; rw [(IsAlgClosed.splits (P k).derivative).natDegree_eq_card_roots.symm, hdeg']
      rw [hflt, hcard, inv_mul_cancel₀ hn_pos.ne'] at hfr; linarith
    rcases hex with ⟨c, hc, hc_ge⟩
    rw [norm_div, Complex.norm_natCast, le_div_iff₀ hd_pos] at hc_ge
    exact hc_ge.trans (le_csSup (hfin.image _).bddAbove ⟨c, (Polynomial.mem_roots hP'_ne).mp hc, rfl⟩)
  set B₀ : ℝ := 4 * C_box + 2
  have hB0_pos : 0 < B₀ := by dsimp [B₀]; positivity
  let R_k : ℕ → ℝ := fun k => maxCritRadius (P k)
  let Q_k : ℕ → ℂ[X] := fun k => rescalePoly (P k) (R_k k)
  let g_k : ℕ → ℂ → ℝ := fun k z =>
    ((d k : ℝ)⁻¹) * logPos (‖(P k).eval ((d k : ℂ) * z)‖ / (B₀ * (R_k k / (d k : ℝ))))
  -- Step 1: `sup_{z ∈ ℂ} |p_k z - g_k z| → 0`!
  have hp_close_g : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z : ℂ,
      |((d k : ℝ)⁻¹) * logPos (‖(P k).eval ((d k : ℂ) * z) - A_k k‖ / r_k k) - g_k k z| < ε := by
    intro ε hε
    let M_log : ℝ := Real.log (8 * B₀ * C_box)
    have hMlog_pos : 0 < M_log := Real.log_pos (by dsimp [B₀]; nlinarith)
    filter_upwards [hR_bounds, hrk_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hd_inf.eventually (Filter.eventually_gt_atTop (M_log / ε))] with k ⟨hR_lo, hR_hi, _⟩ hrk12 hd_big z
    have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
    set B_k : ℝ := B₀ * (R_k k / (d k : ℝ))
    have hBk_lo : 3 ≤ B_k := by
      dsimp [B_k, B₀, R_k]; have : (1 / 2 : ℝ) ≤ maxCritRadius (P k) / (d k : ℝ) := (le_div_iff₀ hd_pos).mpr hR_lo; nlinarith
    have hBk_hi : B_k ≤ B₀ * C_box := by
      dsimp [B_k, R_k]; have : maxCritRadius (P k) / (d k : ℝ) ≤ C_box := (div_le_iff₀ hd_pos).mpr hR_hi; nlinarith
    have hdiff_lp : |logPos (‖(P k).eval ((d k : ℂ) * z) - A_k k‖ / r_k k) - logPos (‖(P k).eval ((d k : ℂ) * z)‖ / B_k)| ≤ M_log := by
      set w : ℂ := (P k).eval ((d k : ℂ) * z)
      by_cases hw2 : ‖w‖ ≤ 2
      · have hlp2 : logPos (‖w‖ / B_k) = 0 := max_eq_left (Real.log_nonpos (div_nonneg (norm_nonneg w) (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)))
        rw [hlp2, sub_zero, abs_of_nonneg (le_max_left _ _)]
        have hwA : ‖w - A_k k‖ ≤ 3 := (norm_sub_le w (A_k k)).trans (by rw [hAk_norm k]; linarith)
        refine max_le hMlog_pos.le ?_
        by_cases h0 : ‖w - A_k k‖ = 0
        · rw [h0, zero_div, Real.log_zero]; exact hMlog_pos.le
        · have hpos : 0 < ‖w - A_k k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          exact (Real.log_le_log (div_pos hpos (hrk_Ioo k).1) (by rw [div_le_iff₀ (hrk_Ioo k).1]; dsimp [B₀]; nlinarith [Set.mem_Ioi.mp hrk12]))
      · push_neg at hw2
        have hwA_lo : ‖w‖ / 2 ≤ ‖w - A_k k‖ := by have := norm_sub_norm_le w (A_k k); rw [hAk_norm k] at this; linarith
        have hwA_hi : ‖w - A_k k‖ ≤ 2 * ‖w‖ := (norm_sub_le w (A_k k)).trans (by rw [hAk_norm k]; linarith)
        have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
          by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
          · rw [max_eq_right ha, max_eq_right hb]
          · rw [max_eq_right ha, max_eq_left (le_of_not_ge hb), sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
          · rw [max_eq_left (le_of_not_ge ha), max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; linarith
          · rw [max_eq_left (le_of_not_ge ha), max_eq_left (le_of_not_ge hb), sub_self, abs_zero]; exact abs_nonneg _
        refine (hmax_lip _ _).trans ?_
        have hsub : Real.log (‖w - A_k k‖ / r_k k) - Real.log (‖w‖ / B_k) =
            Real.log ((‖w - A_k k‖ / ‖w‖) * (B_k / r_k k)) := by
          rw [← Real.log_div (div_pos (by linarith) (hrk_Ioo k).1).ne' (div_pos (by linarith) (by linarith)).ne']
          congr 1; field_simp [(hrk_Ioo k).1.ne', (show ‖w‖ ≠ 0 by linarith), (show B_k ≠ 0 by linarith)]
        rw [hsub, abs_le]
        have hratio_ge : 1 ≤ (‖w - A_k k‖ / ‖w‖) * (B_k / r_k k) := by
          have h1 : (1 / 2 : ℝ) ≤ ‖w - A_k k‖ / ‖w‖ := (le_div_iff₀ (by linarith)).mpr (by linarith)
          have h2 : 3 ≤ B_k / r_k k := (le_div_iff₀ (hrk_Ioo k).1).mpr (by linarith [(hrk_Ioo k).2])
          nlinarith
        have hratio_le : (‖w - A_k k‖ / ‖w‖) * (B_k / r_k k) ≤ 8 * B₀ * C_box := by
          have h1 : ‖w - A_k k‖ / ‖w‖ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
          have h2 : B_k / r_k k ≤ 2 * B₀ * C_box := (div_le_iff₀ (hrk_Ioo k).1).mpr (by nlinarith [Set.mem_Ioi.mp hrk12, hBk_hi, hB0_pos, hCbox])
          have h1nn : 0 ≤ ‖w - A_k k‖ / ‖w‖ := div_nonneg (norm_nonneg _) (by linarith)
          have h2nn : 0 ≤ B_k / r_k k := div_nonneg (by linarith) (hrk_Ioo k).1.le
          nlinarith [hB0_pos, hCbox]
        exact ⟨by linarith [Real.log_nonneg hratio_ge], Real.log_le_log (by linarith) hratio_le⟩
    dsimp [g_k]; rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hd_pos.le)]
    calc ((d k : ℝ)⁻¹) * |logPos (‖(P k).eval ((d k : ℂ) * z) - A_k k‖ / r_k k) - logPos (‖(P k).eval ((d k : ℂ) * z)‖ / B_k)|
        ≤ ((d k : ℝ)⁻¹) * M_log := mul_le_mul_of_nonneg_left hdiff_lp (inv_nonneg.mpr hd_pos.le)
      _ < ε := by rw [inv_mul_lt_iff₀ hd_pos]; exact (div_lt_iff₀ hε).mp hd_big |> fun h => by linarith
  -- Step 2: Prove `TendstoUniformlyOn g_k (fun z => max 0 (H z)) atTop (Metric.closedBall 0 t)` via subsequence uniqueness!
  have hg_unif : TendstoUniformlyOn g_k (fun z => max 0 (H z)) atTop (Metric.closedBall 0 t) := by
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hR_bounds
    -- Shift to `k ≥ N0` where `g_k` is uniformly `4`-Hölder on `ℂ`!
    have hg_holder : ∀ k ≥ N0, ∀ z h : ℂ, |g_k k (z + h) - g_k k z| ≤ 4 * Real.sqrt ‖h‖ := by
      intro k hk z h
      have hRb := hN0 k hk
      have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      have hRk_pos : 0 < R_k k := by dsimp [R_k]; linarith
      have hQnorm : IsNormalized (d k) (Q_k k) := (scale_invariance (d k) (hd2 k) (P k) (hnorm k) (R_k k) hRk_pos).1
      -- `maxCritRadius (Q_k k) = 1` and `maxCritValue (Q_k k) < B₀ / d_k`!
      have hQ_crit_iff : ∀ w : ℂ, (Q_k k).derivative.eval w = 0 ↔ (P k).derivative.eval ((R_k k : ℂ) * w) = 0 := fun w => by
        have hder : (Q_k k).derivative.eval w = (P k).derivative.eval ((R_k k : ℂ) * w) := by
          have h1 : HasDerivAt (fun x => (Q_k k).eval x) ((P k).derivative.eval ((R_k k : ℂ) * w)) w := by
            have h2 := (((P k).hasDerivAt ((R_k k : ℂ) * w)).comp w (by simpa using (hasDerivAt_id w).const_mul (R_k k : ℂ))).const_mul ((R_k k : ℂ)⁻¹)
            have h2' : HasDerivAt (fun x => (Q_k k).eval x) _ w :=
              h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [Q_k, rescalePoly])
            exact h2'.congr_deriv (by field_simp [Complex.ofReal_ne_zero.mpr hRk_pos.ne'])
          exact ((Q_k k).hasDerivAt w).unique h1
        rw [hder]
      have hQR1 : maxCritRadius (Q_k k) = 1 := by
        have hfinP := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).1
        have hneP := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).2.1
        have hneQ : (criticalPoints (Q_k k)).Nonempty := by
          rcases hneP with ⟨c, hc⟩; exact ⟨c / (R_k k : ℂ), (hQ_crit_iff _).mpr (by rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hRk_pos.ne')])⟩
        apply le_antisymm
        · refine csSup_le (hneQ.image _) ?_
          rintro _ ⟨w, hw, rfl⟩
          have hle : ‖(R_k k : ℂ) * w‖ ≤ R_k k := le_csSup (hfinP.image _).bddAbove ⟨_, (hQ_crit_iff w).mp hw, rfl⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRk_pos.le] at hle; nlinarith
        · have hle_P : R_k k ≤ maxCritRadius (Q_k k) * R_k k := by
            refine csSup_le (hneP.image _) ?_
            rintro _ ⟨c, hc, rfl⟩
            have hfinQ := (dualSmaleD_attained (d k) (hd2 k) (Q_k k) hQnorm.1 0 (by rw [hQnorm.2.2]; exact one_ne_zero)).1
            have hw : c / (R_k k : ℂ) ∈ criticalPoints (Q_k k) := (hQ_crit_iff _).mpr (by rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hRk_pos.ne')])
            have h1 : ‖c / (R_k k : ℂ)‖ ≤ maxCritRadius (Q_k k) := le_csSup (hfinQ.image _).bddAbove ⟨_, hw, rfl⟩
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hRk_pos.le, div_le_iff₀ hRk_pos] at h1; exact h1
          nlinarith
      have hQM_lt : maxCritValue (Q_k k) < B₀ / (d k : ℝ) := by
        have hneQ := (dualSmaleD_attained (d k) (hd2 k) (Q_k k) hQnorm.1 0 (by rw [hQnorm.2.2]; exact one_ne_zero)).2.1
        have hle : maxCritValue (Q_k k) ≤ C_box / R_k k := by
          refine csSup_le (hneQ.image _) ?_
          rintro _ ⟨w, hw, rfl⟩
          have hfinP := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).1
          have h1 : ‖(P k).eval ((R_k k : ℂ) * w)‖ ≤ maxCritValue (P k) := le_csSup (hfinP.image _).bddAbove ⟨_, (hQ_crit_iff w).mp hw, rfl⟩
          have hQev : (Q_k k).eval w = ((R_k k : ℂ)⁻¹) * (P k).eval ((R_k k : ℂ) * w) := by simp [Q_k, rescalePoly]
          dsimp only; rw [hQev, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hRk_pos.le, ← div_eq_inv_mul]
          exact div_le_div_of_nonneg_right (h1.trans hRb.2.2) hRk_pos.le
        have hlt : C_box / R_k k < B₀ / (d k : ℝ) := by
          rw [div_lt_div_iff₀ hRk_pos hd_pos]; dsimp [B₀, R_k]; nlinarith [hRb.1]
        linarith
      have hhold := filledLemniscate_holder_equicontinuous (hd2 k) hQnorm hQR1 (div_pos hB0_pos hd_pos) hQM_lt
      -- Notice `g_k k x = g_Q ((d_k / R_k) * x)`!
      have hgk_eq : ∀ x : ℂ, g_k k x = ((d k : ℝ)⁻¹) * logPos (‖(Q_k k).eval (((d k / R_k k : ℝ) : ℂ) * x)‖ / (B₀ / (d k : ℝ))) := fun x => by
        dsimp [g_k, Q_k, rescalePoly]; congr 2
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
          ← mul_assoc, show (R_k k : ℂ) * ((d k / R_k k : ℝ) : ℂ) = (d k : ℂ) by rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hRk_pos.ne']; simp,
          norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hRk_pos.le]
        field_simp [hRk_pos.ne', hd_pos.ne']
      rw [hgk_eq (z + h), hgk_eq z, mul_add]
      refine (hhold (((d k / R_k k : ℝ) : ℂ) * z) (((d k / R_k k : ℝ) : ℂ) * h)).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hd_pos.le hRk_pos.le)]
      have hratio_le2 : (d k : ℝ) / R_k k ≤ 2 := (div_le_iff₀ hRk_pos).mpr (by dsimp [R_k]; linarith [hRb.1])
      calc Real.sqrt (8 * ((d k : ℝ) / R_k k * ‖h‖)) ≤ Real.sqrt (16 * ‖h‖) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg h])
        _ = 4 * Real.sqrt ‖h‖ := by rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    -- Prove every convergent subsequence `g_k (φ m) → g_lim` satisfies `∀ z ∈ ball 0 1, g_lim z = max 0 (H z)`!
    have hsub_id : ∀ (φ : ℕ → ℕ) (g_lim : ℂ → ℝ), StrictMono φ → (∀ m, N0 ≤ φ m) →
        TendstoLocallyUniformly (fun m => g_k (φ m)) g_lim atTop →
        ∀ z ∈ Metric.ball (0 : ℂ) 1, g_lim z = max 0 (H z) := by
      intro φ g_lim hφ hφN0 hglim
      -- Extract further subsequence `τ` along which `R_k (φ (τ m)) / d (φ (τ m)) → ρ_* ∈ [1 / 2, C_box]`!
      have hrat_Icc : ∀ m, R_k (φ m) / (d (φ m) : ℝ) ∈ Set.Icc (1 / 2 : ℝ) C_box := fun m => by
        have hRb := hN0 (φ m) (hφN0 m)
        have hd_p : (0 : ℝ) < (d (φ m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (φ m); omega)
        exact ⟨(le_div_iff₀ hd_p).mpr hRb.1, (div_le_iff₀ hd_p).mpr hRb.2.1⟩
      obtain ⟨ρ_star, hρs_Icc, τ, hτ, hρ_lim⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := C_box)).tendsto_subseq hrat_Icc
      have hρs_pos : 0 < ρ_star := by linarith [hρs_Icc.1]
      let idx : ℕ → ℕ := φ ∘ τ
      have hidx_s : StrictMono idx := hφ.comp hτ
      -- On `Q_idx m := Q_k (idx m)`, `g_Q m w := (d (idx m))⁻¹ logPos (‖(Q_idx m).eval w‖ / (B₀ / d (idx m))) → gQ_lim w := g_lim (ρ_* * w)`!
      let gQ_lim : ℂ → ℝ := fun w => g_lim ((ρ_star : ℂ) * w)
      have hg_lim_cont : Continuous g_lim := hglim.continuous ((Eventually.of_forall fun m => by
        rw [Metric.continuous_iff]; intro z ε hε
        refine ⟨(ε / 5) ^ 2, by positivity, fun w hw => ?_⟩
        have h1 := hg_holder (φ m) (hφN0 m) z (w - z); rw [add_sub_cancel] at h1; rw [Real.dist_eq]
        have hsq : Real.sqrt ‖w - z‖ < ε / 5 := by rw [Real.sqrt_lt' (by positivity)]; simpa [dist_eq_norm] using hw
        linarith).frequently)
      have hgQ_lim_cont : Continuous gQ_lim := hg_lim_cont.comp (continuous_const.mul continuous_id)
      have hglim_Q : TendstoLocallyUniformly
          (fun m w => ((d (idx m) : ℝ)⁻¹) * logPos (‖(Q_k (idx m)).eval w‖ / (B₀ / (d (idx m) : ℝ)))) gQ_lim atTop := by
        rw [tendstoLocallyUniformly_iff_forall_isCompact]; intro K hK
        obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
        let K' : Set ℂ := Metric.closedBall (0 : ℂ) (C_box * max R_K 1)
        have hunif_g := (tendstoLocallyUniformly_iff_forall_isCompact.mp hglim) K' (isCompact_closedBall _ _)
        have huc_g := (isCompact_closedBall (0 : ℂ) (C_box * max R_K 1)).uniformContinuousOn_of_continuous hg_lim_cont.continuousOn
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        obtain ⟨δu, hδu, huc⟩ := Metric.uniformContinuousOn_iff.mp huc_g (ε / 2) (half_pos hε)
        filter_upwards [hτ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hunif_g (ε / 2) (half_pos hε)),
          Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hρ_lim) (δu / max R_K 1) (div_pos hδu (lt_of_lt_of_le zero_lt_one (le_max_right _ _))))] with m hmg hmρ w hw
        have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
        have hR_p : 0 < R_k (idx m) := by dsimp [R_k]; linarith [(hN0 (idx m) (hφN0 (τ m))).1]
        have hQ_eq : ((d (idx m) : ℝ)⁻¹) * logPos (‖(Q_k (idx m)).eval w‖ / (B₀ / (d (idx m) : ℝ))) =
            g_k (idx m) (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w) := by
          dsimp [g_k, Q_k, rescalePoly]; congr 2
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
            ← mul_assoc, show (d (idx m) : ℂ) * ((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) = (R_k (idx m) : ℂ) by
              rw [show (d (idx m) : ℂ) = ((d (idx m) : ℝ) : ℂ) by simp, ← Complex.ofReal_mul, mul_div_cancel₀ _ hd_p.ne'],
            norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_p.le]
          field_simp [hR_p.ne', hd_p.ne']
        rw [hQ_eq, Real.dist_eq]
        have hw_n : ‖w‖ ≤ max R_K 1 := (mem_closedBall_zero_iff.mp (hRK hw)).trans (le_max_left _ _)
        have hm_K' : ((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w ∈ K' := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (hrat_Icc (τ m)).2 hw_n (norm_nonneg w) (by linarith)
        have hρ_K' : (ρ_star : ℂ) * w ∈ K' := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρs_pos.le]
          exact mul_le_mul hρs_Icc.2 hw_n (norm_nonneg w) (by linarith)
        have hdist_u : dist ((ρ_star : ℂ) * w) (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w) < δu := by
          rw [dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          have h1 : |R_k (idx m) / (d (idx m) : ℝ) - ρ_star| < δu / max R_K 1 := by simpa [idx, Real.dist_eq] using hmρ
          have h2 : |R_k (idx m) / (d (idx m) : ℝ) - ρ_star| * max R_K 1 < δu :=
            (lt_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mp h1
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw_n (abs_nonneg _)) h2
        have h1 : |g_lim ((ρ_star : ℂ) * w) - g_lim (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w)| < ε / 2 := by
          simpa [Real.dist_eq] using huc _ hρ_K' _ hm_K' hdist_u
        have h2 : |g_lim (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w) - g_k (idx m) (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w)| < ε / 2 := by
          simpa [idx, Real.dist_eq] using hmg _ hm_K'
        calc |gQ_lim w - g_k (idx m) (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w)|
            = |(g_lim ((ρ_star : ℂ) * w) - g_lim (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w)) +
               (g_lim (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w) - g_k (idx m) (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w))| := by dsimp [gQ_lim]; ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < ε := by linarith
      -- Helper: `Q_k (idx m)` satisfies `IsNormalized`, `maxCritRadius = 1`, `maxCritValue < B₀ / d (idx m)`!
      have hQ_props : ∀ m, IsNormalized (d (idx m)) (Q_k (idx m)) ∧
          (∀ c ∈ criticalCopies (Q_k (idx m)), ‖c‖ ≤ 1) ∧
          maxCritValue (Q_k (idx m)) < B₀ / (d (idx m) : ℝ) ∧
          ((criticalCopies (Q_k (idx m))) = (criticalCopies (P (idx m))).map (fun c => c / (R_k (idx m) : ℂ))) := by
        intro m
        have hRb := hN0 (idx m) (hφN0 (τ m))
        have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
        have hR_p : 0 < R_k (idx m) := by dsimp [R_k]; linarith [hRb.1]
        have hQn := (scale_invariance (d (idx m)) (hd2 (idx m)) (P (idx m)) (hnorm (idx m)) (R_k (idx m)) hR_p).1
        have hder_eq : ∀ w : ℂ, (Q_k (idx m)).derivative.eval w = (P (idx m)).derivative.eval ((R_k (idx m) : ℂ) * w) := fun w => by
          have h1 : HasDerivAt (fun x => (Q_k (idx m)).eval x) ((P (idx m)).derivative.eval ((R_k (idx m) : ℂ) * w)) w := by
            have h2 := (((P (idx m)).hasDerivAt ((R_k (idx m) : ℂ) * w)).comp w (by simpa using (hasDerivAt_id w).const_mul (R_k (idx m) : ℂ))).const_mul ((R_k (idx m) : ℂ)⁻¹)
            have h2' : HasDerivAt (fun x => (Q_k (idx m)).eval x) _ w :=
              h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [Q_k, rescalePoly])
            exact h2'.congr_deriv (by field_simp [Complex.ofReal_ne_zero.mpr hR_p.ne'])
          exact ((Q_k (idx m)).hasDerivAt w).unique h1
        have hroots_eq : criticalCopies (Q_k (idx m)) = (criticalCopies (P (idx m))).map (fun c => c / (R_k (idx m) : ℂ)) := by
          have hP'_ne : (P (idx m)).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm (idx m)).2.2] at this
          have hQ'_ne : (Q_k (idx m)).derivative ≠ 0 := fun h0 => by
            have := congrArg (fun q : ℂ[X] => q.eval 0) h0; rw [hQn.2.2, Polynomial.eval_zero] at this; exact one_ne_zero this
          ext w
          dsimp [criticalCopies]; rw [Multiset.count_map]
          have hrc : Multiset.count w (Q_k (idx m)).derivative.roots = Multiset.count ((R_k (idx m) : ℂ) * w) (P (idx m)).derivative.roots := by
            have hder_mul : deriv (fun x : ℂ => (R_k (idx m) : ℂ) * x) w ≠ 0 := by
              rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]; exact Complex.ofReal_ne_zero.mpr hR_p.ne'
            have hord1 := analyticOrderAt_poly_comp_bihol hP'_ne
              (ψ := fun x : ℂ => (R_k (idx m) : ℂ) * x) (ζ := w) (analyticAt_const.mul analyticAt_id) hder_mul
            have hord2 := analyticOrderAt_poly_comp_bihol hQ'_ne (ψ := id) (ζ := w) analyticAt_id (by simp)
            have hcongr : (fun x => (Q_k (idx m)).derivative.eval x) = fun x => (P (idx m)).derivative.eval ((R_k (idx m) : ℂ) * x) := funext hder_eq
            change analyticOrderAt (fun x => (Q_k (idx m)).derivative.eval x) w = _ at hord2
            rw [hcongr] at hord2
            exact_mod_cast hord2.symm.trans hord1
          rw [hrc]
          have hflt : (P (idx m)).derivative.roots.filter (fun c => w = c / (R_k (idx m) : ℂ)) =
              (P (idx m)).derivative.roots.filter (fun c => (R_k (idx m) : ℂ) * w = c) := by
            congr 1; ext c; exact ⟨fun h => by rw [h, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR_p.ne')],
              fun h => by rw [← h, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR_p.ne')]⟩
          rw [hflt, Multiset.count, Multiset.countP_eq_card_filter]
        have hcrit_le1 : ∀ c ∈ criticalCopies (Q_k (idx m)), ‖c‖ ≤ 1 := fun c hc => by
          rw [hroots_eq] at hc; rcases Multiset.mem_map.mp hc with ⟨c0, hc0, rfl⟩
          have hP'_ne : (P (idx m)).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm (idx m)).2.2] at this
          have hfinP := (dualSmaleD_attained (d (idx m)) (hd2 (idx m)) (P (idx m)) (hnorm (idx m)).1 0 (by rw [(hnorm (idx m)).2.2]; exact one_ne_zero)).1
          have hle : ‖c0‖ ≤ R_k (idx m) := le_csSup (hfinP.image _).bddAbove ⟨c0, (Polynomial.mem_roots hP'_ne).mp hc0, rfl⟩
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_p.le, div_le_one hR_p]; exact hle
        have hQM_lt : maxCritValue (Q_k (idx m)) < B₀ / (d (idx m) : ℝ) := by
          have hneQ := (dualSmaleD_attained (d (idx m)) (hd2 (idx m)) (Q_k (idx m)) hQn.1 0 (by rw [hQn.2.2]; exact one_ne_zero)).2.1
          have hle : maxCritValue (Q_k (idx m)) ≤ C_box / R_k (idx m) := by
            refine csSup_le (hneQ.image _) ?_; rintro _ ⟨w, hw, rfl⟩
            have hfinP := (dualSmaleD_attained (d (idx m)) (hd2 (idx m)) (P (idx m)) (hnorm (idx m)).1 0 (by rw [(hnorm (idx m)).2.2]; exact one_ne_zero)).1
            have hwP : (R_k (idx m) : ℂ) * w ∈ criticalPoints (P (idx m)) := by
              change (P (idx m)).derivative.eval ((R_k (idx m) : ℂ) * w) = 0; rw [← hder_eq w]; exact hw
            have h1 : ‖(P (idx m)).eval ((R_k (idx m) : ℂ) * w)‖ ≤ maxCritValue (P (idx m)) :=
              le_csSup (hfinP.image _).bddAbove ⟨_, hwP, rfl⟩
            have hQev : (Q_k (idx m)).eval w = ((R_k (idx m) : ℂ)⁻¹) * (P (idx m)).eval ((R_k (idx m) : ℂ) * w) := by simp [Q_k, rescalePoly]
            dsimp only; rw [hQev, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_p.le, ← div_eq_inv_mul]
            exact div_le_div_of_nonneg_right (h1.trans hRb.2.2) hR_p.le
          have hlt : C_box / R_k (idx m) < B₀ / (d (idx m) : ℝ) := by rw [div_lt_div_iff₀ hR_p hd_p]; dsimp [B₀, R_k]; nlinarith [hRb.1]
          linarith
        exact ⟨hQn, hcrit_le1, hQM_lt, hroots_eq⟩
      -- Step 2a: `gQ_lim → ∞` at `∞` (from `prop_3_3_cauchy_jensen_upper` at `s = 1`)!
      have hgQ_lim_inf : Tendsto gQ_lim (cocompact ℂ) atTop := by
        rw [Filter.tendsto_atTop]; intro M_val
        rw [Filter.Eventually, Filter.mem_cocompact]
        refine ⟨Metric.closedBall (0 : ℂ) (Real.exp (M_val + 8) + 4), isCompact_closedBall _ _, fun w hw_not => ?_⟩
        have hw : Real.exp (M_val + 8) + 4 < ‖w‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hw_not)
        -- On `closedBall w 2`, let `M_w := sup_{u ∈ closedBall w 2} gQ_lim u`; by `prop_3_3_cauchy_jensen_upper` at `s = 1`, `log (‖w‖ - 1) ≤ M_w`!
        obtain ⟨uM, huM_cb, huM_max⟩ := (isCompact_closedBall w 2).exists_isMaxOn (nonempty_closedBall.mpr (by norm_num)) hgQ_lim_cont.continuousOn
        have hMw_nn : 0 ≤ gQ_lim uM := ge_of_tendsto (hglim_Q.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ uM)) (Eventually.of_forall fun m => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (le_max_left _ _))
        have hlog_le_Mw : Real.log (‖w‖ - 1) ≤ gQ_lim uM := by
          by_contra hlt; push_neg at hlt
          set η : ℝ := (Real.log (‖w‖ - 1) - gQ_lim uM) / 2
          have hη0 : 0 < η := by dsimp [η]; linarith
          have hunif := Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformly_iff_forall_isCompact.mp hglim_Q) (Metric.closedBall w 2) (isCompact_closedBall w 2)) (η / 2) (half_pos hη0)
          have hlog_m0 : Tendsto (fun m => (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * Real.log (B₀ / (d (idx m) : ℝ))) atTop (𝓝 0) := by
            have hd_i := hd_inf.comp hidx_s.tendsto_atTop
            refine squeeze_zero_norm' (a := fun m => (|Real.log B₀| + 2 * Real.sqrt (d (idx m) : ℝ)) / ((d (idx m) - 1 : ℕ) : ℝ)) ?_ ?_
            · filter_upwards [hd_i.eventually (Filter.eventually_gt_atTop 1)] with m hm
              dsimp only [Function.comp_apply] at hm
              have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := by linarith
              have hn_p : (0 : ℝ) < ((d (idx m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_p.le), Real.log_div hB0_pos.ne' hd_p.ne', ← div_eq_inv_mul]
              refine div_le_div_of_nonneg_right ?_ hn_p.le
              have hld : |Real.log (d (idx m) : ℝ)| ≤ 2 * Real.sqrt (d (idx m) : ℝ) := by
                rw [abs_of_nonneg (Real.log_nonneg hm.le)]
                have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hd_p)
                rw [Real.log_sqrt hd_p.le] at this; linarith
              exact (abs_sub _ _).trans (by linarith)
            · have h1 : Tendsto (fun m => |Real.log B₀| / ((d (idx m) - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (by
                  have := (hd_i.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
                  exact this.congr fun m => by dsimp only [Function.comp_apply]; rw [Nat.cast_sub (by have := hd2 (idx m); omega), Nat.cast_one]; ring)
              have h2 : Tendsto (fun m => 2 * Real.sqrt (d (idx m) : ℝ) / ((d (idx m) - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
                refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_
                  (show Tendsto (fun m => 4 / Real.sqrt (d (idx m) : ℝ)) atTop (𝓝 0) from tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hd_i))
                filter_upwards [hd_i.eventually (Filter.eventually_gt_atTop 2)] with m hm
                dsimp only [Function.comp_apply] at hm
                have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := by linarith
                have hn_p : (0 : ℝ) < ((d (idx m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
                rw [div_le_div_iff₀ hn_p (Real.sqrt_pos.mpr hd_p)]
                have hsq : Real.sqrt (d (idx m) : ℝ) * Real.sqrt (d (idx m) : ℝ) = (d (idx m) : ℝ) := Real.mul_self_sqrt hd_p.le
                have hsub : ((d (idx m) - 1 : ℕ) : ℝ) = (d (idx m) : ℝ) - 1 := by rw [Nat.cast_sub (by have := hd2 (idx m); omega), Nat.cast_one]
                rw [hsub]; nlinarith
              simpa [add_div] using h1.add h2
          have hdr_1 : Tendsto (fun m => (d (idx m) : ℝ) / ((d (idx m) - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
            have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp (hd_inf.comp hidx_s.tendsto_atTop))).inv₀ (by norm_num)
            rw [sub_zero, inv_one] at h1
            exact h1.congr fun m => by
              have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
              have hn_p : (0 : ℝ) < ((d (idx m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
              dsimp only [Function.comp_apply]
              rw [Nat.cast_sub (by have := hd2 (idx m); omega), Nat.cast_one] at hn_p ⊢; field_simp [hd_p.ne', hn_p.ne']
          obtain ⟨m, hm1, hm2, hm3⟩ := (hunif.and ((hlog_m0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 4))).and
            (hdr_1.eventually (Iio_mem_nhds (by linarith [div_pos hη0 (by positivity : (0 : ℝ) < 4 * (gQ_lim uM + η / 2 + 1))] : (1 : ℝ) < 1 + η / (4 * (gQ_lim uM + η / 2 + 1))))))).exists
          have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
          have hcj := prop_3_3_cauchy_jensen_upper (hd2 (idx m)) (hQ_props m).1
            (τ := B₀ / (d (idx m) : ℝ)) (div_pos hB0_pos hd_p)
            w (s := 1) (M := gQ_lim uM + η / 2) zero_lt_one (by linarith) (fun u hu => by
              have h1 : |gQ_lim u - ((d (idx m) : ℝ)⁻¹) * logPos (‖(Q_k (idx m)).eval u‖ / (B₀ / (d (idx m) : ℝ)))| < η / 2 := by
                simpa [Real.dist_eq] using hm1 u (by simpa [mul_one] using hu)
              have hmax_u : gQ_lim u ≤ gQ_lim uM := isMaxOn_iff.mp huM_max u (by simpa [mul_one] using hu)
              linarith [(abs_lt.mp h1).1])
          -- LHS of `hcj` is `≥ Real.log (‖w‖ - 1)` because every `c ∈ criticalCopies (Q_k (idx m))` has `‖c‖ ≤ 1`!
          have hlhs_ge : Real.log (‖w‖ - 1) ≤ (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) *
              ((criticalCopies (Q_k (idx m))).map (fun c => Real.log (max 1 ‖w - c‖) - Real.log ‖c‖)).sum := by
            have hcardQ : (criticalCopies (Q_k (idx m))).card = d (idx m) - 1 := by
              have hdeg' : (Q_k (idx m)).derivative.natDegree = d (idx m) - 1 := by
                exact natDegree_derivative_eq_sub_one (hd2 (idx m)) (hQ_props m).1.1
              dsimp [criticalCopies]; rw [(IsAlgClosed.splits (Q_k (idx m)).derivative).natDegree_eq_card_roots.symm, hdeg']
            have hterm : ∀ c ∈ criticalCopies (Q_k (idx m)), Real.log (‖w‖ - 1) ≤ Real.log (max 1 ‖w - c‖) - Real.log ‖c‖ := fun c hc => by
              have hc1 := (hQ_props m).2.1 c hc
              have hc_pos : 0 < ‖c‖ := by
                rw [(hQ_props m).2.2.2] at hc; rcases Multiset.mem_map.mp hc with ⟨c0, hc0, rfl⟩
                have hP'_ne : (P (idx m)).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm (idx m)).2.2] at this
                have hc0p : 0 < ‖c0‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter (hnorm (idx m)) (hinv (idx m)) ((Polynomial.mem_roots hP'_ne).mp hc0))
                have hRp : 0 < R_k (idx m) := by dsimp [R_k]; linarith [(hN0 (idx m) (hφN0 (τ m))).1]
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hRp.le]; exact div_pos hc0p hRp
              have hlogc : Real.log ‖c‖ ≤ 0 := Real.log_nonpos hc_pos.le hc1
              have hwc : ‖w‖ - 1 ≤ max 1 ‖w - c‖ := le_trans (by have := norm_sub_norm_le w c; linarith) (le_max_right _ _)
              have hlogw := Real.log_le_log (by linarith [Real.exp_pos (M_val + 8)]) hwc
              linarith
            have hsum_ge := Multiset.sum_map_le_sum_map _ _ hterm
            rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcardQ] at hsum_ge
            have hn_p : (0 : ℝ) < ((d (idx m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
            have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_p.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hn_p.ne', one_mul] at hmul
          rw [div_one] at hcj
          have hmul_dr : ((d (idx m) : ℝ) / ((d (idx m) - 1 : ℕ) : ℝ)) * (gQ_lim uM + η / 2) ≤ gQ_lim uM + η / 2 + η / 4 := by
            have h1 : ((d (idx m) : ℝ) / ((d (idx m) - 1 : ℕ) : ℝ) - 1) * (gQ_lim uM + η / 2) ≤ η / 4 := by
              have ha : (d (idx m) : ℝ) / ((d (idx m) - 1 : ℕ) : ℝ) - 1 < η / (4 * (gQ_lim uM + η / 2 + 1)) := by linarith
              have hb := (lt_div_iff₀ (by positivity : 0 < 4 * (gQ_lim uM + η / 2 + 1))).mp ha
              nlinarith
            linarith
          have hη_def : 2 * η = Real.log (‖w‖ - 1) - gQ_lim uM := by dsimp [η]; ring
          linarith
        -- `gQ_lim uM - gQ_lim w ≤ 4 * √(2 * ρ_*)`? Even simpler: `gQ_lim` is `√8`-Hölder!
        have hgQ_hold : |gQ_lim uM - gQ_lim w| ≤ 4 := by
          -- Directly from `filledLemniscate_holder_equicontinuous` on `Q_k (idx m)` (`|g_Q m uM - g_Q m w| ≤ √(8 * ‖uM - w‖) ≤ √16 = 4`)!
          have hlim_d := (continuous_abs.tendsto _).comp ((hglim_Q.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ uM)).sub (hglim_Q.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ w)))
          refine le_of_tendsto hlim_d (Eventually.of_forall fun m => ?_)
          have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
          have hR_p : 0 < R_k (idx m) := by dsimp [R_k]; linarith [(hN0 (idx m) (hφN0 (τ m))).1]
          have hQR1 : maxCritRadius (Q_k (idx m)) = 1 := by
            have hneQ := (dualSmaleD_attained (d (idx m)) (hd2 (idx m)) (Q_k (idx m)) (hQ_props m).1.1 0 (by rw [(hQ_props m).1.2.2]; exact one_ne_zero)).2.1
            have hQ'_ne : (Q_k (idx m)).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hQ_props m).1.2.2] at this
            have hP'_ne : (P (idx m)).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm (idx m)).2.2] at this
            apply le_antisymm
            · refine csSup_le (hneQ.image _) ?_; rintro _ ⟨c, hc, rfl⟩; exact (hQ_props m).2.1 c ((Polynomial.mem_roots hQ'_ne).mpr hc)
            · have hneP := (dualSmaleD_attained (d (idx m)) (hd2 (idx m)) (P (idx m)) (hnorm (idx m)).1 0 (by rw [(hnorm (idx m)).2.2]; exact one_ne_zero)).2.1
              have hfinQ := (dualSmaleD_attained (d (idx m)) (hd2 (idx m)) (Q_k (idx m)) (hQ_props m).1.1 0 (by rw [(hQ_props m).1.2.2]; exact one_ne_zero)).1
              have hle_P : R_k (idx m) ≤ maxCritRadius (Q_k (idx m)) * R_k (idx m) := by
                refine csSup_le (hneP.image _) ?_; rintro _ ⟨c0, hc0, rfl⟩
                have hcQ : c0 / (R_k (idx m) : ℂ) ∈ criticalPoints (Q_k (idx m)) :=
                  (Polynomial.mem_roots hQ'_ne).mp (by change _ ∈ criticalCopies (Q_k (idx m)); rw [(hQ_props m).2.2.2]; exact Multiset.mem_map.mpr ⟨c0, (Polynomial.mem_roots hP'_ne).mpr hc0, rfl⟩)
                have h1 : ‖c0 / (R_k (idx m) : ℂ)‖ ≤ maxCritRadius (Q_k (idx m)) := le_csSup (hfinQ.image _).bddAbove ⟨_, hcQ, rfl⟩
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_p.le, div_le_iff₀ hR_p] at h1; exact h1
              nlinarith
          have hh := filledLemniscate_holder_equicontinuous (hd2 (idx m)) (hQ_props m).1 hQR1 (div_pos hB0_pos hd_p) (hQ_props m).2.2.1 w (uM - w)
          rw [add_sub_cancel] at hh
          have hdist : ‖uM - w‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using huM_cb
          exact hh.trans ((Real.sqrt_le_sqrt (show 8 * ‖uM - w‖ ≤ 16 by linarith)).trans (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]))
        have hlog_gt : M_val + 8 ≤ Real.log (‖w‖ - 1) := by
          have h1 : Real.exp (M_val + 8) ≤ ‖w‖ - 1 := by linarith
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
        show M_val ≤ gQ_lim w
        linarith [(abs_le.mp hgQ_hold).2]
      -- Step 2b: On `U₊ := {w : 0 < gQ_lim w}`, `(d (idx m) - 1)⁻¹ log ‖(Q_k (idx m))'(w)‖` converges to a continuous `H_Q w`
      -- (agreeing with `H (ρ_* * w)` on `ball 0 (1 / ρ_*)`)!
      have hpos_avoid : ∀ w : ℂ, 0 < gQ_lim w → ∃ r_w > 0, ∀ᶠ m in atTop, ∀ c ∈ criticalCopies (P (idx m)), r_w ≤ ‖(R_k (idx m) / (d (idx m) : ℝ) : ℝ) * w - c / (d (idx m) : ℂ)‖ := by
        intro w hw
        obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hgQ_lim_cont) w hw
        obtain ⟨u_m, hum_cb, hum_min⟩ := (isCompact_closedBall w (r1 / 2)).exists_isMinOn (nonempty_closedBall.mpr (half_pos hr1).le) hgQ_lim_cont.continuousOn
        have hum_pos : 0 < gQ_lim u_m := hb1 (closedBall_subset_ball (half_lt_self hr1) hum_cb)
        have hunif := Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformly_iff_forall_isCompact.mp hglim_Q) (Metric.closedBall w (r1 / 2)) (isCompact_closedBall w (r1 / 2))) (gQ_lim u_m / 2) (half_pos hum_pos)
        refine ⟨r1 / 4, by positivity, ?_⟩
        filter_upwards [hunif] with m hm c hc
        by_contra hlt; push_neg at hlt
        -- Then `c / R_k ∈ closedBall w (r1 / 2)` is a critical point of `Q_k (idx m)`, so `g_Q m (c / R_k) = 0`, contradicting `> gQ_lim u_m / 2`!
        have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
        have hR_p : 0 < R_k (idx m) := by dsimp [R_k]; linarith [(hN0 (idx m) (hφN0 (τ m))).1]
        have hratio_ge : (1 / 2 : ℝ) ≤ R_k (idx m) / (d (idx m) : ℝ) := (hrat_Icc (τ m)).1
        have hcQ_cb : c / (R_k (idx m) : ℂ) ∈ Metric.closedBall w (r1 / 2) := by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
          have hrew : w - c / (R_k (idx m) : ℂ) = (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ)⁻¹) *
              (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)) := by
            have hd_cne : (d (idx m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd2 (idx m); omega)
            push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR_p.ne', hd_cne]
          rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h1 : (R_k (idx m) / (d (idx m) : ℝ))⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
          nlinarith [norm_nonneg (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ))]
        have h1 : |gQ_lim (c / (R_k (idx m) : ℂ)) - ((d (idx m) : ℝ)⁻¹) * logPos (‖(Q_k (idx m)).eval (c / (R_k (idx m) : ℂ))‖ / (B₀ / (d (idx m) : ℝ)))| < gQ_lim u_m / 2 := by
          simpa [Real.dist_eq] using hm _ hcQ_cb
        have hQ'_ne : (Q_k (idx m)).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hQ_props m).1.2.2] at this
        have hcQ_crit : c / (R_k (idx m) : ℂ) ∈ criticalPoints (Q_k (idx m)) :=
          (Polynomial.mem_roots hQ'_ne).mp (by
            rw [show (Q_k (idx m)).derivative.roots = criticalCopies (Q_k (idx m)) from rfl, (hQ_props m).2.2.2]
            exact Multiset.mem_map.mpr ⟨c, hc, rfl⟩)
        have hfinQ := (dualSmaleD_attained (d (idx m)) (hd2 (idx m)) (Q_k (idx m)) (hQ_props m).1.1 0 (by rw [(hQ_props m).1.2.2]; exact one_ne_zero)).1
        have hQval_lt : ‖(Q_k (idx m)).eval (c / (R_k (idx m) : ℂ))‖ < B₀ / (d (idx m) : ℝ) :=
          lt_of_le_of_lt (le_csSup (hfinQ.image _).bddAbove ⟨_, hcQ_crit, rfl⟩) (hQ_props m).2.2.1
        have hlp0 : logPos (‖(Q_k (idx m)).eval (c / (R_k (idx m) : ℂ))‖ / (B₀ / (d (idx m) : ℝ))) = 0 := by
          by_cases h0 : ‖(Q_k (idx m)).eval (c / (R_k (idx m) : ℂ))‖ = 0
          · simp [logPos, h0]
          · exact max_eq_left (Real.log_nonpos (div_nonneg (norm_nonneg _) (by positivity)) ((div_le_one (by positivity)).mpr hQval_lt.le))
        have hmin_c : gQ_lim u_m ≤ gQ_lim (c / (R_k (idx m) : ℂ)) := isMinOn_iff.mp hum_min _ hcQ_cb
        rw [hlp0, mul_zero, sub_zero, abs_of_nonneg (by linarith)] at h1
        linarith
      -- Global denominator convergence `((d (idx m) - 1)⁻¹) * ∑_c log ‖c / d_k‖ → 0` (reused by both `hHQ_loc` and `hH_le0`)!
      have hclamp_c_glob : Continuous clamp1 :=
        (Complex.continuous_ofReal.comp (continuous_const.div (continuous_norm.max continuous_const)
          (fun u => (lt_of_lt_of_le (by linarith : 0 < C_box) (le_max_right ‖u‖ C_box)).ne'))).mul continuous_id
      have hlim_den_glob : Tendsto (fun m => (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) *
          ((criticalCopies (P (idx m))).map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum) atTop (𝓝 0) := by
        let ψ_d : ℂ × ℂ → ℝ := fun p => Real.log (max (1 / 2) ‖clamp1 p.1‖)
        have hψd_c : Continuous ψ_d := by
          rw [continuous_iff_continuousAt]; intro p
          exact ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × ℂ => max (1 / 2) ‖clamp1 q.1‖)
            (Real.continuousAt_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)).ne')
            (continuous_const.max (continuous_norm.comp (hclamp_c_glob.comp continuous_fst))).continuousAt
        have hψd_bdd : ∃ M : ℝ, ∀ p, |ψ_d p| ≤ M := ⟨max |Real.log (1 / 2)| |Real.log C_box|, fun p => by
          have hcl_le : ‖clamp1 p.1‖ ≤ C_box := by
            dsimp [clamp1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            by_cases h : ‖p.1‖ ≤ C_box; rw [max_eq_right h, div_self (by linarith), one_mul]; exact h
            push_neg at h; rw [max_eq_left h.le, div_mul_cancel₀ _ (by linarith)]
          have hlo : (1 / 2 : ℝ) ≤ max (1 / 2) ‖clamp1 p.1‖ := le_max_left _ _
          have hhi : max (1 / 2) ‖clamp1 p.1‖ ≤ C_box := max_le (by linarith) hcl_le
          dsimp [ψ_d]; rw [abs_le]
          exact ⟨by linarith [Real.log_le_log (by norm_num) hlo, neg_abs_le (Real.log (1 / 2)), le_max_left |Real.log (1 / 2)| |Real.log C_box|],
                 (Real.log_le_log (by positivity) hhi).trans ((le_abs_self _).trans (le_max_right _ _))⟩⟩
        have hμ_d0 : μ ψ_d = 0 := by
          have h1 := hsupp_TA (fun p => max (ψ_d p) 0) (hψd_c.max continuous_const)
            (let ⟨M, hM⟩ := hψd_bdd; ⟨max M 0, fun p => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hM p) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩)
            (fun _ _ => le_max_right _ _) (fun u hu => by
              have hcl : clamp1 u = u := by dsimp [clamp1]; rw [hu, max_eq_right hCbox, div_self (by linarith), Complex.ofReal_one, one_mul]
              dsimp [ψ_d]; rw [hcl, hu, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), Real.log_one, max_self])
          have h2 := hsupp_TA (fun p => max (-ψ_d p) 0) (hψd_c.neg.max continuous_const)
            (let ⟨M, hM⟩ := hψd_bdd; ⟨max M 0, fun p => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((neg_le_abs _).trans (hM p) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩)
            (fun _ _ => le_max_right _ _) (fun u hu => by
              have hcl : clamp1 u = u := by dsimp [clamp1]; rw [hu, max_eq_right hCbox, div_self (by linarith), Complex.ofReal_one, one_mul]
              dsimp [ψ_d]; rw [hcl, hu, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), Real.log_one, neg_zero, max_self])
          have hlim1 := hweak (fun p => max (ψ_d p) 0) (hψd_c.max continuous_const)
            (let ⟨M, hM⟩ := hψd_bdd; ⟨max M 0, fun p => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hM p) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩)
          have hlim2 := hweak (fun p => max (-ψ_d p) 0) (hψd_c.neg.max continuous_const)
            (let ⟨M, hM⟩ := hψd_bdd; ⟨max M 0, fun p => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((neg_le_abs _).trans (hM p) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩)
          rw [h1] at hlim1; rw [h2] at hlim2
          have hsub_lim := hlim1.sub hlim2; rw [sub_self] at hsub_lim
          refine tendsto_nhds_unique (hweak ψ_d hψd_c hψd_bdd) (hsub_lim.congr fun k => ?_)
          rw [← mul_sub]; congr 1
          have hsum_s : ∀ M : Multiset ℂ, (M.map (fun c => max (ψ_d (c / (d k : ℂ), (P k).eval c)) 0)).sum -
              (M.map (fun c => max (-ψ_d (c / (d k : ℂ), (P k).eval c)) 0)).sum =
              (M.map (fun c => ψ_d (c / (d k : ℂ), (P k).eval c))).sum := fun M => by
            induction M using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons]
              have hsp : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
                by_cases h : 0 ≤ x; rw [max_eq_left h, max_eq_right (by linarith)]; ring
                push_neg at h; rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
              linarith [hsp (ψ_d (a / (d k : ℂ), (P k).eval a))]
          exact hsum_s _
        have hlim_ψd := (hweak ψ_d hψd_c hψd_bdd).comp hidx_s.tendsto_atTop; rw [hμ_d0] at hlim_ψd
        have hdiff0 : Tendsto (fun m => (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) *
            ((criticalCopies (P (idx m))).map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum -
            (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) *
            ((criticalCopies (P (idx m))).map (fun c => ψ_d (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
            (by simpa [add_zero, mul_zero] using (hlog_in.comp hidx_s.tendsto_atTop).add ((hfrac_in.comp hidx_s.tendsto_atTop).const_mul (Real.log 2)))
          filter_upwards [hidx_s.tendsto_atTop.eventually hev_box] with m hmb
          have hn_nn : (0 : ℝ) ≤ ((d (idx m) - 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hn_nn]
          have hpart := (Multiset.filter_add_not (fun c => ‖c / (d (idx m) : ℂ)‖ < 1 / 2) (criticalCopies (P (idx m)))).symm
          have hout_eq : (((criticalCopies (P (idx m))).filter (fun c => ¬ ‖c / (d (idx m) : ℂ)‖ < 1 / 2)).map
              (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum =
              (((criticalCopies (P (idx m))).filter (fun c => ¬ ‖c / (d (idx m) : ℂ)‖ < 1 / 2)).map
              (fun c => ψ_d (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum := by
            congr 1; apply Multiset.map_congr rfl; intro c hc
            have hge := not_lt.mp (Multiset.mem_filter.mp hc).2
            have hle := (hmb c (Multiset.mem_filter.mp hc).1).1
            have hcl : clamp1 (c / (d (idx m) : ℂ)) = c / (d (idx m) : ℂ) := by
              dsimp [clamp1]; rw [max_eq_right hle, div_self (by linarith), Complex.ofReal_one, one_mul]
            dsimp [ψ_d]; rw [hcl, max_eq_right hge]
          conv_lhs => rw [hpart, Multiset.map_add, Multiset.sum_add, Multiset.map_add, Multiset.sum_add, hout_eq]
          set S_m := (criticalCopies (P (idx m))).filter (fun c => ‖c / (d (idx m) : ℂ)‖ < 1 / 2)
          set T_m := (((criticalCopies (P (idx m))).filter (fun c => ¬ ‖c / (d (idx m) : ℂ)‖ < 1 / 2)).map
              (fun c => ψ_d (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum
          have hrew : (S_m.map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum + T_m -
              ((S_m.map (fun c => ψ_d (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum + T_m) =
              (S_m.map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum -
              (S_m.map (fun c => ψ_d (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum := by ring
          rw [hrew]
          have h1 : |(S_m.map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum| ≤ (S_m.map (fun c => |Real.log ‖c / (d (idx m) : ℂ)‖|)).sum := by
            have hi : ∀ M : Multiset ℂ, |(M.map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum| ≤ (M.map (fun c => |Real.log ‖c / (d (idx m) : ℂ)‖|)).sum := fun M => by
              induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (abs_add_le _ _).trans (by linarith)
            exact hi S_m
          have h2 : |(S_m.map (fun c => ψ_d (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum| ≤ Real.log 2 * (S_m.card : ℝ) := by
            have hconst_d : ∀ c ∈ S_m, ψ_d (c / (d (idx m) : ℂ), (P (idx m)).eval c) = -Real.log 2 := fun c hc => by
              have hlt := (Multiset.mem_filter.mp hc).2
              have hle := (hmb c (Multiset.mem_filter.mp hc).1).1
              have hcl : clamp1 (c / (d (idx m) : ℂ)) = c / (d (idx m) : ℂ) := by
                dsimp [clamp1]; rw [max_eq_right hle, div_self (by linarith), Complex.ofReal_one, one_mul]
              dsimp [ψ_d]; rw [hcl, max_eq_left hlt.le, one_div, Real.log_inv]
            rw [Multiset.map_congr rfl hconst_d, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
              abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.log_pos one_lt_two).le, mul_comm]
          have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
          have h4 := mul_le_mul_of_nonneg_left h3 hn_nn
          have hnorm_c : ∀ c : ℂ, ‖c / (d (idx m) : ℂ)‖ = ‖c‖ / (d (idx m) : ℝ) := fun c => by
            rw [norm_div, Complex.norm_natCast]
          have hSm_eq : S_m = (criticalCopies (P (idx m))).filter (fun x => ‖x‖ / (d (idx m) : ℝ) < 2⁻¹) :=
            Multiset.filter_congr fun c _ => by rw [hnorm_c, one_div]
          have hsum_eq : (S_m.map (fun c => |Real.log ‖c / (d (idx m) : ℂ)‖|)).sum =
              (((criticalCopies (P (idx m))).filter (fun x => ‖x‖ / (d (idx m) : ℝ) < 2⁻¹)).map
                (fun x => |Real.log (‖x‖ / (d (idx m) : ℝ))|)).sum := by
            rw [hSm_eq]; congr 1; exact Multiset.map_congr rfl fun c _ => by rw [hnorm_c]
          have hcard_eq : (S_m.card : ℝ) =
              (((criticalCopies (P (idx m))).filter (fun x => ‖x‖ / (d (idx m) : ℝ) < 2⁻¹)).card : ℝ) := by
            rw [hSm_eq]
          have hcomm : (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) *
              (Real.log 2 * (((criticalCopies (P (idx m))).filter (fun x => ‖x‖ / (d (idx m) : ℝ) < 2⁻¹)).card : ℝ)) =
              Real.log 2 * ((((d (idx m) - 1 : ℕ) : ℝ)⁻¹) *
                (((criticalCopies (P (idx m))).filter (fun x => ‖x‖ / (d (idx m) : ℝ) < 2⁻¹)).card : ℝ)) := by ring
          rw [mul_add, hsum_eq, hcard_eq, hcomm] at h4
          exact h4
        simpa using hdiff0.add hlim_ψd
      -- Define `H_Q w := limUnder atTop (fun m => ((d (idx m) - 1 : ℕ) : ℝ)⁻¹ * Real.log ‖(Q_k (idx m)).derivative.eval w‖)`!
      let H_Q : ℂ → ℝ := fun w => limUnder atTop (fun m => (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖(Q_k (idx m)).derivative.eval w‖)
      have hHQ_of_avoid : ∀ (w : ℂ) (r_w : ℝ), 0 < r_w →
          (∀ᶠ m in atTop, ∀ c ∈ criticalCopies (P (idx m)), r_w ≤ ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖) →
          ∀ w' ∈ Metric.ball w (r_w / (4 * C_box)),
          Tendsto (fun m => (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖(Q_k (idx m)).derivative.eval w'‖) atTop
            (𝓝 (σ (fun u => Real.log (max (r_w / 4) ‖(ρ_star : ℂ) * w' - u‖)))) := by
        intro w r_w hrw0 hrav w' hw'
        have hdist_ge : ∀ᶠ m in atTop, ∀ c ∈ criticalCopies (P (idx m)), r_w / 2 ≤ ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)‖ := by
          filter_upwards [hrav] with m hm c hc
          have h1 := hm c hc
          have h2 : ‖w' - w‖ < r_w / (4 * C_box) := by simpa [mem_ball, dist_eq_norm] using hw'
          have h3 : ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * (w' - w)‖ < r_w / 4 := by
            have hrat_lo : (1 / 2 : ℝ) ≤ R_k (idx m) / (d (idx m) : ℝ) := (hrat_Icc (τ m)).1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            have ha := (hrat_Icc (τ m)).2
            have hb : (R_k (idx m) / (d (idx m) : ℝ)) * ‖w' - w‖ ≤ C_box * ‖w' - w‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
            have hc' : C_box * ‖w' - w‖ < C_box * (r_w / (4 * C_box)) := mul_lt_mul_of_pos_left h2 (by linarith)
            have h5 : C_box * (r_w / (4 * C_box)) = r_w / 4 := by field_simp [(show C_box ≠ 0 by linarith)]
            linarith
          have htri := norm_sub_norm_le (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ))
            (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * (w - w'))
          have hrew : (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)) -
              (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * (w - w')) =
              ((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ) := by ring
          rw [hrew, norm_mul, norm_sub_rev w w', ← norm_mul] at htri; linarith
        let ψ_num : ℂ × ℂ → ℝ := fun p => Real.log (max (r_w / 4) ‖(ρ_star : ℂ) * w' - clamp1 p.1‖)
        have hψn_c : Continuous ψ_num := by
          rw [continuous_iff_continuousAt]; intro p
          exact ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × ℂ => max (r_w / 4) ‖(ρ_star : ℂ) * w' - clamp1 q.1‖)
            (Real.continuousAt_log (lt_of_lt_of_le (by positivity : 0 < r_w / 4) (le_max_left _ _)).ne')
            (continuous_const.max (continuous_norm.comp (continuous_const.sub (hclamp_c_glob.comp continuous_fst)))).continuousAt
        have hψn_bdd : ∃ M : ℝ, ∀ p, |ψ_num p| ≤ M := by
          refine ⟨max |Real.log (r_w / 4)| |Real.log (r_w / 4 + C_box * ‖w'‖ + C_box)|, fun p => ?_⟩
          have hlo : r_w / 4 ≤ max (r_w / 4) ‖(ρ_star : ℂ) * w' - clamp1 p.1‖ := le_max_left _ _
          have hhi : max (r_w / 4) ‖(ρ_star : ℂ) * w' - clamp1 p.1‖ ≤ r_w / 4 + C_box * ‖w'‖ + C_box := by
            refine max_le (by nlinarith [norm_nonneg w', hCbox]) ?_
            have hcl_le : ‖clamp1 p.1‖ ≤ C_box := by
              dsimp [clamp1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              by_cases h : ‖p.1‖ ≤ C_box; rw [max_eq_right h, div_self (by linarith), one_mul]; exact h
              push_neg at h; rw [max_eq_left h.le, div_mul_cancel₀ _ (by linarith)]
            calc ‖(ρ_star : ℂ) * w' - clamp1 p.1‖ ≤ ‖(ρ_star : ℂ) * w'‖ + ‖clamp1 p.1‖ := norm_sub_le _ _
              _ = ρ_star * ‖w'‖ + ‖clamp1 p.1‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρs_pos.le]
              _ ≤ r_w / 4 + C_box * ‖w'‖ + C_box := by nlinarith [hρs_Icc.2, norm_nonneg w']
          dsimp [ψ_num]; rw [abs_le]
          exact ⟨by linarith [Real.log_le_log (by positivity) hlo, neg_abs_le (Real.log (r_w / 4)), le_max_left |Real.log (r_w / 4)| |Real.log (r_w / 4 + C_box * ‖w'‖ + C_box)|],
                 (Real.log_le_log (by positivity) hhi).trans ((le_abs_self _).trans (le_max_right _ _))⟩
        have htot := ((hweak ψ_num hψn_c hψn_bdd).comp hidx_s.tendsto_atTop).sub hlim_den_glob; rw [sub_zero] at htot
        have hdiff_q : Tendsto (fun m =>
            (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖(Q_k (idx m)).derivative.eval w'‖ -
            ((((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P (idx m))).map (fun c => ψ_num (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum -
             (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P (idx m))).map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
          have hρ_ev := (Metric.tendsto_atTop.mp hρ_lim) (min (r_w / (4 * (‖w'‖ + 1))) (ε * r_w / (8 * (‖w'‖ + 1)))) (lt_min (by positivity) (by positivity))
          obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((hdist_ge.and (hidx_s.tendsto_atTop.eventually hev_box)).and (Filter.eventually_atTop.mpr hρ_ev))
          refine ⟨M, fun m hm => ?_⟩
          rcases hM m hm with ⟨⟨hdge, hmb⟩, hmρ⟩
          have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
          have hn_p : (0 : ℝ) < ((d (idx m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
          have hR_p : 0 < R_k (idx m) := by dsimp [R_k]; linarith [(hN0 (idx m) (hφN0 (τ m))).1]
          have hder : (Q_k (idx m)).derivative.eval w' = (P (idx m)).derivative.eval ((d (idx m) : ℂ) * (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w')) := by
            have h1 : HasDerivAt (fun x => (Q_k (idx m)).eval x) ((P (idx m)).derivative.eval ((R_k (idx m) : ℂ) * w')) w' := by
              have h2 := (((P (idx m)).hasDerivAt ((R_k (idx m) : ℂ) * w')).comp w' (by simpa using (hasDerivAt_id w').const_mul (R_k (idx m) : ℂ))).const_mul ((R_k (idx m) : ℂ)⁻¹)
              have h2' : HasDerivAt (fun x => (Q_k (idx m)).eval x) _ w' :=
                h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [Q_k, rescalePoly])
              exact h2'.congr_deriv (by field_simp [Complex.ofReal_ne_zero.mpr hR_p.ne'])
            rw [((Q_k (idx m)).hasDerivAt w').unique h1]; congr 1
            have hd_cne : (d (idx m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd2 (idx m); omega)
            push_cast; field_simp [hd_cne]
          have hQ'_nz : (Q_k (idx m)).derivative.eval w' ≠ 0 := by
            rw [hder]; intro h0
            have hP'_ne : (P (idx m)).derivative ≠ 0 := fun h' => by have := congrArg (fun q : ℂ[X] => q.eval 0) h'; simp [(hnorm (idx m)).2.2] at this
            have hc_mem : (d (idx m) : ℂ) * (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w') ∈ criticalCopies (P (idx m)) := (Polynomial.mem_roots hP'_ne).mpr h0
            have h1 := hdge _ hc_mem
            rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by have := hd2 (idx m); omega)), sub_self, norm_zero] at h1; linarith
          have hlogQ_eq : Real.log ‖(Q_k (idx m)).derivative.eval w'‖ =
              ((criticalCopies (P (idx m))).map (fun c => Real.log ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)‖)).sum -
              ((criticalCopies (P (idx m))).map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum := by
            rw [hder] at hQ'_nz ⊢
            have hP'_ne : (P (idx m)).derivative ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hQ'_nz; exact hQ'_nz rfl
            have hpeq := (IsAlgClosed.splits (P (idx m)).derivative).eq_prod_roots
            have hz1 := congrArg (fun q : ℂ[X] => q.eval ((d (idx m) : ℂ) * (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w'))) hpeq
            have hz0 := congrArg (fun q : ℂ[X] => q.eval 0) hpeq
            rw [(hnorm (idx m)).2.2] at hz0
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
              Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, zero_sub] at hz1 hz0
            have hc_ne0 : ∀ c ∈ criticalCopies (P (idx m)), c ≠ 0 := fun c hc h0 => by
              have : (0 : ℂ) ∈ ((P (idx m)).derivative.roots.map (fun a => -a)) := Multiset.mem_map.mpr ⟨c, hc, by simp [h0]⟩
              rw [Multiset.prod_eq_zero this, mul_zero] at hz0; exact one_ne_zero hz0
            have hprod_eq : (P (idx m)).derivative.eval ((d (idx m) : ℂ) * (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w')) =
                ((criticalCopies (P (idx m))).map (fun c => -(((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)) / (c / (d (idx m) : ℂ)))).prod := by
              have hind : ∀ M : Multiset ℂ, (∀ c ∈ M, c ≠ 0) →
                  (M.map (fun c => (d (idx m) : ℂ) * (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w') - c)).prod =
                  (M.map (fun c => -c)).prod *
                  (M.map (fun c => -(((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)) / (c / (d (idx m) : ℂ)))).prod := fun M hM => by
                induction M using Multiset.induction_on with
                | empty => simp
                | cons c s ih =>
                  have hcne := hM c (Multiset.mem_cons_self c s)
                  have hd_cne : (d (idx m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd2 (idx m); omega)
                  simp only [Multiset.map_cons, Multiset.prod_cons, ih (fun c' hc' => hM c' (Multiset.mem_cons_of_mem hc'))]
                  have hfac : (d (idx m) : ℂ) * (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w') - c =
                      (-c) * (-(((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)) / (c / (d (idx m) : ℂ))) := by
                    field_simp [hcne, hd_cne]
                  rw [hfac]; ring
              dsimp [criticalCopies] at hind ⊢
              rw [hz1, hind ((P (idx m)).derivative.roots) hc_ne0, ← mul_assoc, ← hz0, one_mul]
            rw [hprod_eq]
            have hlog_p : ∀ M : Multiset ℂ, (∀ c ∈ M, c ≠ 0 ∧ ((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ) ≠ 0) →
                Real.log ‖(M.map (fun c => -(((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)) / (c / (d (idx m) : ℂ)))).prod‖ =
                (M.map (fun c => Real.log ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)‖)).sum -
                (M.map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum := fun M hM => by
              induction M using Multiset.induction_on with
              | empty => simp
              | cons c s ih =>
                have hcm := hM c (Multiset.mem_cons_self c s)
                have hcd_ne : c / (d (idx m) : ℂ) ≠ 0 := div_ne_zero hcm.1 (Nat.cast_ne_zero.mpr (by have := hd2 (idx m); omega))
                have hnz1 : ‖-(((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)) / (c / (d (idx m) : ℂ))‖ ≠ 0 :=
                  norm_ne_zero_iff.mpr (div_ne_zero (neg_ne_zero.mpr hcm.2) hcd_ne)
                have hnz2 : ‖(s.map (fun x => -(((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - x / (d (idx m) : ℂ)) / (x / (d (idx m) : ℂ)))).prod‖ ≠ 0 :=
                  norm_ne_zero_iff.mpr (by intro h0; rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨x, hx, hx0⟩
                                           have hx1 := hM x (Multiset.mem_cons_of_mem hx)
                                           exact div_ne_zero (neg_ne_zero.mpr hx1.2) (div_ne_zero hx1.1 (Nat.cast_ne_zero.mpr (by have := hd2 (idx m); omega))) hx0)
                rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
                  norm_mul, Real.log_mul hnz1 hnz2, ih (fun c' hc' => hM c' (Multiset.mem_cons_of_mem hc')),
                  norm_div, norm_neg, Real.log_div (norm_ne_zero_iff.mpr hcm.2) (norm_ne_zero_iff.mpr hcd_ne)]
                ring
            exact hlog_p _ fun c hc => ⟨hc_ne0 c hc, norm_pos_iff.mp (lt_of_lt_of_le (half_pos hrw0) (hdge c hc))⟩
          rw [dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, hlogQ_eq, mul_sub,
            show ∀ a b c : ℝ, a - b - (c - b) = a - c by intros; ring, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_p.le)]
          have hcard : (criticalCopies (P (idx m))).card = d (idx m) - 1 := by
            have hdeg' : (P (idx m)).derivative.natDegree = d (idx m) - 1 := by exact natDegree_derivative_eq_sub_one (hd2 (idx m)) (hnorm (idx m)).1
            dsimp [criticalCopies]; rw [(IsAlgClosed.splits (P (idx m)).derivative).natDegree_eq_card_roots.symm, hdeg']
          have hterm_diff : ∀ c ∈ criticalCopies (P (idx m)),
              |Real.log ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)‖ - ψ_num (c / (d (idx m) : ℂ), (P (idx m)).eval c)| < ε := fun c hc => by
            have hcl : clamp1 (c / (d (idx m) : ℂ)) = c / (d (idx m) : ℂ) := by
              dsimp [clamp1]; rw [max_eq_right (hmb c hc).1, div_self (by linarith), Complex.ofReal_one, one_mul]
            dsimp [ψ_num]; rw [hcl]
            have h1 := hdge c hc
            have hρ1 : |R_k (idx m) / (d (idx m) : ℝ) - ρ_star| < r_w / (4 * (‖w'‖ + 1)) := lt_of_lt_of_le (by simpa [idx, Real.dist_eq] using hmρ) (min_le_left _ _)
            have hρ2 : |R_k (idx m) / (d (idx m) : ℝ) - ρ_star| < ε * r_w / (8 * (‖w'‖ + 1)) := lt_of_lt_of_le (by simpa [idx, Real.dist_eq] using hmρ) (min_le_right _ _)
            have hdiff_v : ‖(((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)) - ((ρ_star : ℂ) * w' - c / (d (idx m) : ℂ))‖ < min (r_w / 4) (ε * r_w / 8) := by
              have hrew : (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)) - ((ρ_star : ℂ) * w' - c / (d (idx m) : ℂ)) =
                  (((R_k (idx m) / (d (idx m) : ℝ) - ρ_star : ℝ) : ℂ) * w') := by push_cast; ring
              rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              refine lt_min ?_ ?_
              · have := (lt_div_iff₀ (by positivity : 0 < 4 * (‖w'‖ + 1))).mp hρ1; nlinarith [abs_nonneg (R_k (idx m) / (d (idx m) : ℝ) - ρ_star), norm_nonneg w']
              · have := (lt_div_iff₀ (by positivity : 0 < 8 * (‖w'‖ + 1))).mp hρ2; nlinarith [abs_nonneg (R_k (idx m) / (d (idx m) : ℝ) - ρ_star), norm_nonneg w']
            have h2_ge : r_w / 4 ≤ ‖(ρ_star : ℂ) * w' - c / (d (idx m) : ℂ)‖ := by
              have htri := abs_norm_sub_norm_le (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)) ((ρ_star : ℂ) * w' - c / (d (idx m) : ℂ))
              have hlt := lt_of_le_of_lt htri (lt_of_lt_of_le hdiff_v (min_le_left _ _))
              linarith [(abs_lt.mp hlt).2]
            rw [max_eq_right h2_ge]
            have hlog_mvt : ∀ x y : ℝ, r_w / 4 ≤ x → r_w / 4 ≤ y → |Real.log x - Real.log y| ≤ (4 / r_w) * |x - y| := fun x y hx hy => by
              wlog hxy : x ≤ y generalizing x y
              · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x hy hx (le_of_not_ge hxy)
              rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) hxy)), neg_sub,
                abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, ← Real.log_div (by linarith) (by linarith)]
              have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y) (by linarith : 0 < x))
              have hb : y / x - 1 = (y - x) / x := by field_simp [show x ≠ 0 by linarith]
              have hc' : (y - x) / x ≤ (4 / r_w) * (y - x) := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hrw0]; nlinarith
              linarith
            have habs_n : |‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)‖ - ‖(ρ_star : ℂ) * w' - c / (d (idx m) : ℂ)‖| < ε * r_w / 8 :=
              lt_of_le_of_lt (abs_norm_sub_norm_le _ _) (lt_of_lt_of_le hdiff_v (min_le_right _ _))
            have h3 := (hlog_mvt _ _ (by linarith) h2_ge).trans (mul_le_mul_of_nonneg_left habs_n.le (by positivity))
            have h4 : (4 / r_w) * (ε * r_w / 8) = ε / 2 := by field_simp [hrw0.ne']; ring
            linarith
          have hsub_sum : ∀ M : Multiset ℂ, (M.map (fun c => Real.log ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)‖)).sum -
              (M.map (fun c => ψ_num (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum =
              (M.map (fun c => Real.log ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)‖ - ψ_num (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum := fun M => by
            induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]; ring
          rw [hsub_sum]
          have habs_s : ∀ M : Multiset ℂ, |(M.map (fun c => Real.log ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)‖ - ψ_num (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum| ≤
              (M.map (fun c => |Real.log ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)‖ - ψ_num (c / (d (idx m) : ℂ), (P (idx m)).eval c)|)).sum := fun M => by
            induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (abs_add_le _ _).trans (by linarith)
          have hlt_sum : ((criticalCopies (P (idx m))).map (fun c => |Real.log ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w' - c / (d (idx m) : ℂ)‖ - ψ_num (c / (d (idx m) : ℂ), (P (idx m)).eval c)|)).sum <
              ((d (idx m) - 1 : ℕ) : ℝ) * ε := by
            have hne_m : (criticalCopies (P (idx m))) ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard; have := hd2 (idx m); omega
            obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hne_m
            obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem hc₀
            rw [hS', Multiset.map_cons, Multiset.sum_cons]
            have h1 := hterm_diff c₀ hc₀
            have h2 := Multiset.sum_map_le_sum_map _ _ (s := S') (fun c hc => (hterm_diff c (by rw [hS']; exact Multiset.mem_cons_of_mem hc)).le)
            rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h2
            have hcard' : (S'.card : ℝ) + 1 = ((d (idx m) - 1 : ℕ) : ℝ) := by
              have := congrArg Multiset.card hS'; rw [hcard, Multiset.card_cons] at this; exact_mod_cast this.symm
            nlinarith
          have hmul := mul_lt_mul_of_pos_left ((habs_s _).trans_lt hlt_sum) (inv_pos.mpr hn_p)
          rwa [← mul_assoc, inv_mul_cancel₀ hn_p.ne', one_mul] at hmul
        simpa [ψ_num, σ] using hdiff_q.add htot
      have hHQ_loc : ∀ w : ℂ, 0 < gQ_lim w → ∃ r_w > 0, ∀ w' ∈ Metric.ball w (r_w / (4 * C_box)),
          Tendsto (fun m => (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖(Q_k (idx m)).derivative.eval w'‖) atTop
            (𝓝 (σ (fun u => Real.log (max (r_w / 4) ‖(ρ_star : ℂ) * w' - u‖)))) := fun w hw =>
        let ⟨r_w, hrw0, hrav⟩ := hpos_avoid w hw; ⟨r_w, hrw0, hHQ_of_avoid w r_w hrw0 hrav⟩
      -- `H_Q` is continuous on `{w : 0 < gQ_lim w}` and `H_Q w` is the limit of `((d (idx m) - 1)⁻¹) log ‖(Q_k (idx m))'(w)‖`!
      have hHQ_lim : ∀ w : ℂ, 0 < gQ_lim w → Tendsto (fun m => (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖(Q_k (idx m)).derivative.eval w‖) atTop (𝓝 (H_Q w)) := by
        intro w hw
        obtain ⟨r_w, hrw0, hball⟩ := hHQ_loc w hw
        have hlim := hball w (mem_ball_self (by positivity))
        have heq : H_Q w = σ (fun u => Real.log (max (r_w / 4) ‖(ρ_star : ℂ) * w - u‖)) := hlim.limUnder_eq
        rwa [heq]
      have hHQ_cont : ContinuousOn H_Q {w : ℂ | 0 < gQ_lim w} := by
        intro w hw
        obtain ⟨r_w, hrw0, hball⟩ := hHQ_loc w hw
        have heq_ball : ∀ w' ∈ Metric.ball w (r_w / (4 * C_box)), H_Q w' = σ (fun u => Real.log (max (r_w / 4) ‖(ρ_star : ℂ) * w' - u‖)) :=
          fun w' hw' => (hball w' hw').limUnder_eq
        -- `w' ↦ σ (fun u => log (max (r_w / 4) ‖ρ_* w' - u‖))` is `(4 C_box / r_w)`-Lipschitz, hence continuous at `w`!
        have hlip_s : ContinuousAt (fun w' : ℂ => σ (fun u => Real.log (max (r_w / 4) ‖(ρ_star : ℂ) * w' - u‖))) w := by
          -- Use `source_marginal_potential_holomorphic`? Even simpler: `hlim_w' - hlim_w` is limit of `(4 C_box / r_w)`-Lipschitz averages!
          rw [Metric.continuousAt_iff]; intro ε hε
          refine ⟨min (r_w / (4 * C_box)) (ε * r_w / (8 * C_box)), lt_min (by positivity) (by positivity), fun w' hw' => ?_⟩
          have hw'b : w' ∈ Metric.ball w (r_w / (4 * C_box)) := lt_of_lt_of_le hw' (min_le_left _ _)
          have h1 := hball w' hw'b; have h2 := hball w (mem_ball_self (by positivity))
          -- Compare via `hweak` Lipschitz bound `(4 / r_w) * ρ_* * ‖w' - w‖ < ε`!
          let ψ1 : ℂ × ℂ → ℝ := fun p => Real.log (max (r_w / 4) ‖(ρ_star : ℂ) * w' - clamp1 p.1‖)
          let ψ2 : ℂ × ℂ → ℝ := fun p => Real.log (max (r_w / 4) ‖(ρ_star : ℂ) * w - clamp1 p.1‖)
          have hclamp_c : Continuous clamp1 :=
            (Complex.continuous_ofReal.comp (continuous_const.div (continuous_norm.max continuous_const)
              (fun u => (lt_of_lt_of_le (by linarith : 0 < C_box) (le_max_right ‖u‖ C_box)).ne'))).mul continuous_id
          have hcont_ψ : ∀ x : ℂ, Continuous (fun p : ℂ × ℂ => Real.log (max (r_w / 4) ‖(ρ_star : ℂ) * x - clamp1 p.1‖)) := fun x => by
            rw [continuous_iff_continuousAt]; intro p
            exact ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × ℂ => max (r_w / 4) ‖(ρ_star : ℂ) * x - clamp1 q.1‖)
              (Real.continuousAt_log (lt_of_lt_of_le (by positivity : 0 < r_w / 4) (le_max_left _ _)).ne')
              (continuous_const.max (continuous_norm.comp (continuous_const.sub (hclamp_c.comp continuous_fst)))).continuousAt
          have hbdd_ψ : ∀ x : ℂ, ∃ M : ℝ, ∀ p : ℂ × ℂ, |Real.log (max (r_w / 4) ‖(ρ_star : ℂ) * x - clamp1 p.1‖)| ≤ M := fun x =>
            ⟨max |Real.log (r_w / 4)| |Real.log (r_w / 4 + C_box * ‖x‖ + C_box)|, fun p => by
              have hcl_le : ‖clamp1 p.1‖ ≤ C_box := by
                dsimp [clamp1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                by_cases h : ‖p.1‖ ≤ C_box
                · rw [max_eq_right h, div_self (by linarith), one_mul]; exact h
                · push_neg at h; rw [max_eq_left h.le, div_mul_cancel₀ _ (by linarith)]
              have hlo : r_w / 4 ≤ max (r_w / 4) ‖(ρ_star : ℂ) * x - clamp1 p.1‖ := le_max_left _ _
              have hhi : max (r_w / 4) ‖(ρ_star : ℂ) * x - clamp1 p.1‖ ≤ r_w / 4 + C_box * ‖x‖ + C_box :=
                max_le (by nlinarith [norm_nonneg x, hCbox]) ((norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρs_pos.le]; nlinarith [hρs_Icc.2, norm_nonneg x]))
              rw [abs_le]; exact ⟨by linarith [Real.log_le_log (by positivity) hlo, neg_abs_le (Real.log (r_w / 4)), le_max_left |Real.log (r_w / 4)| |Real.log (r_w / 4 + C_box * ‖x‖ + C_box)|],
                (Real.log_le_log (by positivity) hhi).trans ((le_abs_self _).trans (le_max_right _ _))⟩⟩
          have hlim_diff := (continuous_abs.tendsto _).comp ((hweak ψ1 (hcont_ψ w') (hbdd_ψ w')).sub (hweak ψ2 (hcont_ψ w) (hbdd_ψ w)))
          have hle_lip : |μ ψ1 - μ ψ2| ≤ (4 / r_w) * (ρ_star * ‖w' - w‖) := by
            refine le_of_tendsto hlim_diff (Eventually.of_forall fun k => ?_)
            have hn_p : (0 : ℝ) < ((d k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
            have hcard : (criticalCopies (P k)).card = d k - 1 := by
              have hdeg' : (P k).derivative.natDegree = d k - 1 := by exact natDegree_derivative_eq_sub_one (hd2 k) (hnorm k).1
              dsimp [criticalCopies]; rw [(IsAlgClosed.splits (P k).derivative).natDegree_eq_card_roots.symm, hdeg']
            dsimp only [Function.comp_apply]
            rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_p.le)]
            have hsub_s : ∀ M : Multiset ℂ, (M.map (fun c => ψ1 (c / (d k : ℂ), (P k).eval c))).sum - (M.map (fun c => ψ2 (c / (d k : ℂ), (P k).eval c))).sum =
                (M.map (fun c => ψ1 (c / (d k : ℂ), (P k).eval c) - ψ2 (c / (d k : ℂ), (P k).eval c))).sum := fun M => by
              induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith
            rw [hsub_s]
            have habs_s : ∀ M : Multiset ℂ, |(M.map (fun c => ψ1 (c / (d k : ℂ), (P k).eval c) - ψ2 (c / (d k : ℂ), (P k).eval c))).sum| ≤
                (M.map (fun c => |ψ1 (c / (d k : ℂ), (P k).eval c) - ψ2 (c / (d k : ℂ), (P k).eval c)|)).sum := fun M => by
              induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (abs_add_le _ _).trans (by linarith)
            have hpt_l : ∀ c : ℂ, |ψ1 (c / (d k : ℂ), (P k).eval c) - ψ2 (c / (d k : ℂ), (P k).eval c)| ≤ (4 / r_w) * (ρ_star * ‖w' - w‖) := fun c => by
              dsimp [ψ1, ψ2]
              have hlog_mvt : ∀ x y : ℝ, r_w / 4 ≤ x → r_w / 4 ≤ y → |Real.log x - Real.log y| ≤ (4 / r_w) * |x - y| := fun x y hx hy => by
                wlog hxy : x ≤ y generalizing x y
                · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x hy hx (le_of_not_ge hxy)
                rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) hxy)), neg_sub,
                  abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, ← Real.log_div (by linarith) (by linarith)]
                have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y) (by linarith : 0 < x))
                have hb : y / x - 1 = (y - x) / x := by field_simp [show x ≠ 0 by linarith]
                have hc' : (y - x) / x ≤ (4 / r_w) * (y - x) := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hrw0]; nlinarith
                linarith
              refine (hlog_mvt _ _ (le_max_left _ _) (le_max_left _ _)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
              have hmax_l : ∀ a b : ℝ, |max (r_w / 4) a - max (r_w / 4) b| ≤ |a - b| := fun a b => by
                by_cases ha : r_w / 4 ≤ a <;> by_cases hb : r_w / 4 ≤ b
                · rw [max_eq_right ha, max_eq_right hb]
                · rw [max_eq_right ha, max_eq_left (le_of_not_ge hb), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
                · rw [max_eq_left (le_of_not_ge ha), max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
                · rw [max_eq_left (le_of_not_ge ha), max_eq_left (le_of_not_ge hb), sub_self, abs_zero]; exact abs_nonneg _
              refine (hmax_l _ _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
              have hrew : ((ρ_star : ℂ) * w' - clamp1 (c / (d k : ℂ))) - ((ρ_star : ℂ) * w - clamp1 (c / (d k : ℂ))) = (ρ_star : ℂ) * (w' - w) := by ring
              rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρs_pos.le]
            have hle := (habs_s (criticalCopies (P k))).trans
              (Multiset.sum_map_le_sum_map (s := criticalCopies (P k))
                (fun c => |ψ1 (c / (d k : ℂ), (P k).eval c) - ψ2 (c / (d k : ℂ), (P k).eval c)|)
                (fun _ => (4 / r_w) * (ρ_star * ‖w' - w‖)) fun c _ => hpt_l c)
            rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard] at hle
            have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_p.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hn_p.ne', one_mul] at hmul
          rw [Real.dist_eq]
          have hdw : ‖w' - w‖ < ε * r_w / (8 * C_box) := by simpa [dist_eq_norm] using lt_of_lt_of_le hw' (min_le_right _ _)
          have hlt : (4 / r_w) * (ρ_star * ‖w' - w‖) < ε := by
            have h1 : (4 / r_w) * (C_box * (ε * r_w / (8 * C_box))) = ε / 2 := by field_simp [hrw0.ne', (show C_box ≠ 0 by linarith)]; ring
            have h2 : ρ_star * ‖w' - w‖ ≤ C_box * ‖w' - w‖ := mul_le_mul_of_nonneg_right hρs_Icc.2 (norm_nonneg _)
            have h3 : C_box * ‖w' - w‖ < C_box * (ε * r_w / (8 * C_box)) := mul_lt_mul_of_pos_left hdw (by linarith)
            nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hrw0]
          exact lt_of_le_of_lt hle_lip hlt
        exact (hlip_s.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by positivity))) fun w' hw' => (heq_ball w' hw').symm)).continuousWithinAt
      -- Apply `prop_3_3_eq_on_pos_set` to `Q_k ∘ idx`!
      have heq_pos := prop_3_3_eq_on_pos_set (d ∘ idx) (Q_k ∘ idx) B₀ hB0_pos (fun m => hd2 _)
        (hd_inf.comp hidx_s.tendsto_atTop) (fun m => (hQ_props m).1) (fun m => (hQ_props m).2.2.1)
        gQ_lim H_Q hgQ_lim_cont hHQ_cont hglim_Q hgQ_lim_inf hHQ_lim
      -- Conclude `g_lim z = max 0 (H z)` for EVERY `z ∈ ball 0 1`!
      intro z hz
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      set w : ℂ := z / (ρ_star : ℂ)
      have hρw : (ρ_star : ℂ) * w = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hρs_pos.ne')
      have hg_nn : 0 ≤ g_lim z := ge_of_tendsto (hglim.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ z)) (Eventually.of_forall fun m => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (le_max_left _ _))
      -- Helper: for ANY `s ∈ (0, (1 - ‖z‖) / (2 * ρ_*))`, `σ (fun u => Real.log (max (ρ_* s) ‖z - u‖)) = H z`!
      have hH_eq_trunc : ∀ r_t : ℝ, 0 < r_t → r_t < 1 - ‖z‖ →
          σ (fun u => Real.log (max r_t ‖z - u‖)) = H z := fun r_t hrt0 hrt1 => by
        -- Both agree on `𝕋` since `‖u‖ = 1 → ‖z - u‖ ≥ 1 - ‖z‖ > r_t` and `‖z - u‖ = ‖1 - z * invSafe u‖`!
        let ψ1 : ℂ × ℂ → ℝ := fun p => Real.log (max r_t ‖z - clamp1 p.1‖)
        let ψ2 : ℂ × ℂ → ℝ := fun p => Real.log ‖1 - z * invSafe (clamp1 p.1)‖
        have hclamp_c : Continuous clamp1 :=
          (Complex.continuous_ofReal.comp (continuous_const.div (continuous_norm.max continuous_const)
            (fun u => (lt_of_lt_of_le (by linarith : 0 < C_box) (le_max_right ‖u‖ C_box)).ne'))).mul continuous_id
        have hinvS_c : Continuous invSafe :=
          Complex.conjCLE.continuous.div (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).max continuous_const))
            (fun u => Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')
        have hinvS_le1 : ∀ u : ℂ, ‖invSafe u‖ ≤ 1 := fun u => by
          dsimp [invSafe]; rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_trans zero_le_one (le_max_right _ _)), div_le_one (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
          by_cases h : ‖u‖ ≤ 1; exact h.trans (le_max_right _ _); push_neg at h; exact (by nlinarith : ‖u‖ ≤ ‖u‖ ^ 2).trans (le_max_left _ _)
        have h1_c : Continuous ψ1 := by
          rw [continuous_iff_continuousAt]; intro p
          exact ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × ℂ => max r_t ‖z - clamp1 q.1‖)
            (Real.continuousAt_log (lt_of_lt_of_le hrt0 (le_max_left _ _)).ne')
            (continuous_const.max (continuous_norm.comp (continuous_const.sub (hclamp_c.comp continuous_fst)))).continuousAt
        have h2_c : Continuous ψ2 := by
          rw [continuous_iff_continuousAt]; intro p
          have hpos : 0 < ‖1 - z * invSafe (clamp1 p.1)‖ := by
            have := norm_sub_norm_le (1 : ℂ) (z * invSafe (clamp1 p.1)); rw [norm_one, norm_mul] at this
            nlinarith [hinvS_le1 (clamp1 p.1), norm_nonneg z]
          exact ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × ℂ => ‖1 - z * invSafe (clamp1 q.1)‖)
            (Real.continuousAt_log hpos.ne')
            (continuous_norm.comp (continuous_const.sub (continuous_const.mul (hinvS_c.comp (hclamp_c.comp continuous_fst))))).continuousAt
        have h1_bdd : ∃ M : ℝ, ∀ p, |ψ1 p| ≤ M := ⟨max |Real.log r_t| |Real.log (r_t + 1 + C_box)|, fun p => by
          have hcl_le : ‖clamp1 p.1‖ ≤ C_box := by
            dsimp [clamp1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            by_cases h : ‖p.1‖ ≤ C_box; rw [max_eq_right h, div_self (by linarith), one_mul]; exact h
            push_neg at h; rw [max_eq_left h.le, div_mul_cancel₀ _ (by linarith)]
          have hlo := le_max_left r_t ‖z - clamp1 p.1‖
          have hhi : max r_t ‖z - clamp1 p.1‖ ≤ r_t + 1 + C_box := max_le (by linarith) ((norm_sub_le _ _).trans (by linarith))
          dsimp [ψ1]; rw [abs_le]; exact ⟨by linarith [Real.log_le_log hrt0 hlo, neg_abs_le (Real.log r_t), le_max_left |Real.log r_t| |Real.log (r_t + 1 + C_box)|],
            (Real.log_le_log (by positivity) hhi).trans ((le_abs_self _).trans (le_max_right _ _))⟩⟩
        have h2_bdd : ∃ M : ℝ, ∀ p, |ψ2 p| ≤ M := ⟨max |Real.log (1 - ‖z‖)| |Real.log 2|, fun p => by
          have hlo : 1 - ‖z‖ ≤ ‖1 - z * invSafe (clamp1 p.1)‖ := by
            have := norm_sub_norm_le (1 : ℂ) (z * invSafe (clamp1 p.1)); rw [norm_one, norm_mul] at this
            nlinarith [hinvS_le1 (clamp1 p.1), norm_nonneg z]
          have hhi : ‖1 - z * invSafe (clamp1 p.1)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, norm_mul]; nlinarith [hinvS_le1 (clamp1 p.1), norm_nonneg z])
          dsimp [ψ2]; rw [abs_le]; exact ⟨by linarith [Real.log_le_log (by linarith) hlo, neg_abs_le (Real.log (1 - ‖z‖)), le_max_left |Real.log (1 - ‖z‖)| |Real.log 2|],
            (Real.log_le_log (by linarith) hhi).trans ((le_abs_self _).trans (le_max_right _ _))⟩⟩
        have hd0 : μ (fun p => |ψ1 p - ψ2 p|) = 0 := hsupp_TA _ (continuous_abs.comp (h1_c.sub h2_c))
          (let ⟨M1, hM1⟩ := h1_bdd; let ⟨M2, hM2⟩ := h2_bdd; ⟨M1 + M2, fun p => by rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hM1 p, hM2 p])⟩)
          (fun _ _ => abs_nonneg _) fun u hu => by
            have hcl : clamp1 u = u := by dsimp [clamp1]; rw [hu, max_eq_right hCbox, div_self (by linarith), Complex.ofReal_one, one_mul]
            have hge : r_t ≤ ‖z - u‖ := by have := norm_sub_norm_le u z; rw [hu, norm_sub_rev] at this; linarith
            have hinv_u : invSafe u = u⁻¹ := by
              dsimp [invSafe]; rw [hu, one_pow, max_self, Complex.ofReal_one, div_one]
              exact eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num)
            have hnorm_eq : ‖z - u‖ = ‖1 - z * u⁻¹‖ := by
              have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
              have : 1 - z * u⁻¹ = (u - z) * u⁻¹ := by field_simp [hu_ne]
              rw [this, norm_mul, norm_inv, hu, inv_one, mul_one, norm_sub_rev]
            dsimp [ψ1, ψ2]; rw [hcl, max_eq_right hge, hinv_u, hnorm_eq, sub_self, abs_zero]
        have hlim_d := hweak (fun p => |ψ1 p - ψ2 p|) (continuous_abs.comp (h1_c.sub h2_c)) (let ⟨M1, hM1⟩ := h1_bdd; let ⟨M2, hM2⟩ := h2_bdd; ⟨M1 + M2, fun p => by rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hM1 p, hM2 p])⟩)
        rw [hd0] at hlim_d
        have habs_lim := (continuous_abs.tendsto _).comp ((hweak ψ1 h1_c h1_bdd).sub (hweak ψ2 h2_c h2_bdd))
        have hle0 : |μ ψ1 - μ ψ2| ≤ 0 := le_of_tendsto_of_tendsto habs_lim hlim_d (Eventually.of_forall fun k => by
          have hn_nn : (0 : ℝ) ≤ ((d k - 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
          dsimp only [Function.comp_apply]
          rw [← mul_sub, abs_mul, abs_of_nonneg hn_nn]; refine mul_le_mul_of_nonneg_left ?_ hn_nn
          have hs : ∀ M : Multiset ℂ, |(M.map (fun c => ψ1 (c / (d k : ℂ), (P k).eval c))).sum - (M.map (fun c => ψ2 (c / (d k : ℂ), (P k).eval c))).sum| ≤
              (M.map (fun c => |ψ1 (c / (d k : ℂ), (P k).eval c) - ψ2 (c / (d k : ℂ), (P k).eval c)|)).sum := fun M => by
            induction M using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons]
              have hsp : ψ1 (a / (d k : ℂ), (P k).eval a) + (s.map (fun c => ψ1 (c / (d k : ℂ), (P k).eval c))).sum -
                  (ψ2 (a / (d k : ℂ), (P k).eval a) + (s.map (fun c => ψ2 (c / (d k : ℂ), (P k).eval c))).sum) =
                  (ψ1 (a / (d k : ℂ), (P k).eval a) - ψ2 (a / (d k : ℂ), (P k).eval a)) +
                  ((s.map (fun c => ψ1 (c / (d k : ℂ), (P k).eval c))).sum - (s.map (fun c => ψ2 (c / (d k : ℂ), (P k).eval c))).sum) := by ring
              rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
          exact hs _)
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
      rcases lt_or_eq_of_le hg_nn with hpos | hzero
      · -- `g_lim z > 0`: shrink avoidance radius to `r_w' := min r_w (1 - ‖z‖)` so `r_w' / 4 < 1 - ‖z‖` and `H_Q w = H z`!
        have hw_pos : 0 < gQ_lim w := by dsimp [gQ_lim]; rwa [hρw]
        have h1 : gQ_lim w = H_Q w := heq_pos w hw_pos
        obtain ⟨r_w, hrw0, hrav⟩ := hpos_avoid w hw_pos
        set r_w' : ℝ := min r_w (1 - ‖z‖)
        have hrw'0 : 0 < r_w' := lt_min hrw0 (by linarith)
        have hrav' : ∀ᶠ m in atTop, ∀ c ∈ criticalCopies (P (idx m)), r_w' ≤ ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖ :=
          hrav.mono fun m hm c hc => (min_le_left _ _).trans (hm c hc)
        have hlim_w' := hHQ_of_avoid w r_w' hrw'0 hrav' w (mem_ball_self (by positivity))
        have hHQ_eq_H : H_Q w = H z := by
          dsimp [H_Q]; rw [hlim_w'.limUnder_eq, hρw]
          exact hH_eq_trunc (r_w' / 4) (by positivity) (by linarith [min_le_right r_w (1 - ‖z‖)])
        conv_lhs => rw [← hρw]
        rw [show g_lim ((ρ_star : ℂ) * w) = gQ_lim w from rfl, h1, hHQ_eq_H, max_eq_right (by linarith [h1, hHQ_eq_H])]
      · -- `g_lim z = 0`: apply `prop_3_3_cauchy_jensen_upper` at `w = z / ρ_*` with small `s > 0` to get `H z ≤ 0 = g_lim z`!
        have hH_le0 : H z ≤ 0 := by
          by_contra hHpos; push_neg at hHpos
          have hgQ_w0 : gQ_lim w = 0 := by dsimp [gQ_lim]; rw [hρw]; exact hzero.symm
          obtain ⟨δg, hδg, hbg⟩ := Metric.continuousAt_iff.mp (hgQ_lim_cont.continuousAt (x := w)) (H z / 4) (by positivity)
          set s : ℝ := min (δg / 4) ((1 - ‖z‖) / (4 * ρ_star))
          have hs0 : 0 < s := lt_min (by positivity) (by positivity)
          have hsρ_lt : s * ρ_star < 1 - ‖z‖ := by
            have h1 : s ≤ (1 - ‖z‖) / (4 * ρ_star) := min_le_right _ _
            have h2 := (le_div_iff₀ (by positivity : 0 < 4 * ρ_star)).mp h1; linarith
          have hcb_le : ∀ u ∈ Metric.closedBall w (2 * s), gQ_lim u < H z / 4 := fun u hu => by
            have hd : dist u w < δg := lt_of_le_of_lt (mem_closedBall.mp hu) (by have : s ≤ δg / 4 := min_le_left _ _; linarith)
            have h1 := hbg hd; rw [hgQ_w0, Real.dist_eq, sub_zero] at h1; exact (abs_lt.mp h1).2
          -- LHS of `prop_3_3_cauchy_jensen_upper` converges to `σ (fun u => log (max (s * ρ_*) ‖z - u‖)) - 0 = H z`!
          let ψ_cj : ℂ × ℂ → ℝ := fun p => Real.log (max (s * ρ_star) ‖z - clamp1 p.1‖)
          have hψcj_c : Continuous ψ_cj := by
            rw [continuous_iff_continuousAt]; intro p
            exact ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × ℂ => max (s * ρ_star) ‖z - clamp1 q.1‖)
              (Real.continuousAt_log (lt_of_lt_of_le (by positivity : 0 < s * ρ_star) (le_max_left _ _)).ne')
              (continuous_const.max (continuous_norm.comp (continuous_const.sub (hclamp_c_glob.comp continuous_fst)))).continuousAt
          have hψcj_bdd : ∃ M : ℝ, ∀ p, |ψ_cj p| ≤ M := ⟨max |Real.log (s * ρ_star)| |Real.log (s * ρ_star + 1 + C_box)|, fun p => by
            have hcl_le : ‖clamp1 p.1‖ ≤ C_box := by
              dsimp [clamp1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              by_cases h : ‖p.1‖ ≤ C_box; rw [max_eq_right h, div_self (by linarith), one_mul]; exact h
              push_neg at h; rw [max_eq_left h.le, div_mul_cancel₀ _ (by linarith)]
            have hlo := le_max_left (s * ρ_star) ‖z - clamp1 p.1‖
            have hhi : max (s * ρ_star) ‖z - clamp1 p.1‖ ≤ s * ρ_star + 1 + C_box := max_le (by linarith) ((norm_sub_le _ _).trans (by linarith [mul_pos hs0 hρs_pos]))
            dsimp [ψ_cj]; rw [abs_le]
            exact ⟨by linarith [Real.log_le_log (by positivity) hlo, neg_abs_le (Real.log (s * ρ_star)), le_max_left |Real.log (s * ρ_star)| |Real.log (s * ρ_star + 1 + C_box)|],
                   (Real.log_le_log (by positivity) hhi).trans ((le_abs_self _).trans (le_max_right _ _))⟩⟩
          have hμ_cj : μ ψ_cj = H z := hH_eq_trunc (s * ρ_star) (by positivity) hsρ_lt
          have hlim_cj_main := ((hweak ψ_cj hψcj_c hψcj_bdd).comp hidx_s.tendsto_atTop).sub hlim_den_glob
          rw [hμ_cj, sub_zero] at hlim_cj_main
          -- Compare `log (max s ‖w - c/R_k‖) - log ‖c/R_k‖ = log (max (s (R_k/d_k)) ‖(R_k/d_k) w - c/d_k‖) - log ‖c/d_k‖` with `ψ_cj - log ‖c/d_k‖`!
          have hcj_lim : Tendsto (fun m => (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) *
              ((criticalCopies (Q_k (idx m))).map (fun c => Real.log (max s ‖w - c‖) - Real.log ‖c‖)).sum) atTop (𝓝 (H z)) := by
            have hdiff_0 : Tendsto (fun m => (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) *
                ((criticalCopies (Q_k (idx m))).map (fun c => Real.log (max s ‖w - c‖) - Real.log ‖c‖)).sum -
                ((((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P (idx m))).map (fun c => ψ_cj (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum -
                 (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P (idx m))).map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum)) atTop (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
              have hρ_ev := (Metric.tendsto_atTop.mp hρ_lim) (min (ρ_star / 2) (ε * (s * ρ_star / 2) / (2 * (s + ‖w‖ + 1)))) (lt_min (half_pos hρs_pos) (by positivity))
              obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((hidx_s.tendsto_atTop.eventually hev_box).and (Filter.eventually_atTop.mpr hρ_ev))
              refine ⟨M, fun m hm => ?_⟩
              rcases hM m hm with ⟨hmb, hmρ⟩
              have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
              have hn_p : (0 : ℝ) < ((d (idx m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
              have hR_p : 0 < R_k (idx m) := by dsimp [R_k]; linarith [(hN0 (idx m) (hφN0 (τ m))).1]
              have hρm_pos : 0 < R_k (idx m) / (d (idx m) : ℝ) := div_pos hR_p hd_p
              have hρm_ge : ρ_star / 2 ≤ R_k (idx m) / (d (idx m) : ℝ) := by
                have h1 : |R_k (idx m) / (d (idx m) : ℝ) - ρ_star| < ρ_star / 2 := lt_of_lt_of_le (by simpa [idx, Real.dist_eq] using hmρ) (min_le_left _ _)
                linarith [(abs_lt.mp h1).1]
              -- Rewrite Q-sum into P-sum using `(hQ_props m).2.2.2`:
              have hrew_Q : ((criticalCopies (Q_k (idx m))).map (fun c => Real.log (max s ‖w - c‖) - Real.log ‖c‖)).sum =
                  ((criticalCopies (P (idx m))).map (fun c => Real.log (max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖))).sum -
                  ((criticalCopies (P (idx m))).map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum := by
                rw [(hQ_props m).2.2.2, Multiset.map_map]
                have hsub_s : ∀ M : Multiset ℂ, (∀ c ∈ M, c ≠ 0) →
                    (M.map (fun c => Real.log (max s ‖w - c / (R_k (idx m) : ℂ)‖) - Real.log ‖c / (R_k (idx m) : ℂ)‖)).sum =
                    (M.map (fun c => Real.log (max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖))).sum -
                    (M.map (fun c => Real.log ‖c / (d (idx m) : ℂ)‖)).sum := fun M hM => by
                  induction M using Multiset.induction_on with
                  | empty => simp
                  | cons c cs ih =>
                    have hc_ne := hM c (Multiset.mem_cons_self c cs)
                    have hscale1 : max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖ =
                        (R_k (idx m) / (d (idx m) : ℝ)) * max s ‖w - c / (R_k (idx m) : ℂ)‖ := by
                      have hsubc : ((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ) =
                          ((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * (w - c / (R_k (idx m) : ℂ)) := by
                        field_simp [Complex.ofReal_ne_zero.mpr hR_p.ne', Complex.ofReal_ne_zero.mpr hd_p.ne']; push_cast; ring
                      rw [hsubc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρm_pos.le, mul_max_of_nonneg _ _ hρm_pos.le, mul_comm s]
                    have hscale2 : ‖c / (d (idx m) : ℂ)‖ = (R_k (idx m) / (d (idx m) : ℝ)) * ‖c / (R_k (idx m) : ℂ)‖ := by
                      rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hR_p.le]; field_simp [hR_p.ne', hd_p.ne']
                    have hmax_pos : 0 < max s ‖w - c / (R_k (idx m) : ℂ)‖ := lt_of_lt_of_le hs0 (le_max_left _ _)
                    have hcR_pos : 0 < ‖c / (R_k (idx m) : ℂ)‖ := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_p.le]; exact div_pos (norm_pos_iff.mpr hc_ne) hR_p
                    simp only [Multiset.map_cons, Multiset.sum_cons, ih (fun c' hc' => hM c' (Multiset.mem_cons_of_mem hc')),
                      hscale1, hscale2, Real.log_mul hρm_pos.ne' hmax_pos.ne', Real.log_mul hρm_pos.ne' hcR_pos.ne']
                    ring
                exact hsub_s _ fun c hc h0 => by
                  have hP'_ne : (P (idx m)).derivative ≠ 0 := fun h' => by have := congrArg (fun q : ℂ[X] => q.eval 0) h'; simp [(hnorm (idx m)).2.2] at this
                  have h1 := (Polynomial.mem_roots hP'_ne).mp hc; dsimp [Polynomial.IsRoot] at h1; rw [h0, (hnorm (idx m)).2.2] at h1; exact one_ne_zero h1
              rw [dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, hrew_Q, mul_sub,
                show ∀ a b c : ℝ, a - b - (c - b) = a - c by intros; ring, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_p.le)]
              have hcard : (criticalCopies (P (idx m))).card = d (idx m) - 1 := by
                have hdeg' : (P (idx m)).derivative.natDegree = d (idx m) - 1 := by exact natDegree_derivative_eq_sub_one (hd2 (idx m)) (hnorm (idx m)).1
                dsimp [criticalCopies]; rw [(IsAlgClosed.splits (P (idx m)).derivative).natDegree_eq_card_roots.symm, hdeg']
              -- Termwise `< ε` since `|max (s ρ_m) ‖ρ_m w - u‖ - max (s ρ_*) ‖ρ_* w - u‖| ≤ (s + ‖w‖) |ρ_m - ρ_*|`!
              have hterm_d : ∀ c ∈ criticalCopies (P (idx m)),
                  |Real.log (max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖) -
                   ψ_cj (c / (d (idx m) : ℂ), (P (idx m)).eval c)| < ε := fun c hc => by
                have hcl : clamp1 (c / (d (idx m) : ℂ)) = c / (d (idx m) : ℂ) := by
                  dsimp [clamp1]; rw [max_eq_right (hmb c hc).1, div_self (by linarith), Complex.ofReal_one, one_mul]
                dsimp [ψ_cj]; rw [hcl, ← hρw]
                set a_lo : ℝ := s * ρ_star / 2
                have ha_lo0 : 0 < a_lo := by dsimp [a_lo]; positivity
                have hx_ge : a_lo ≤ max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖ :=
                  le_trans (by dsimp [a_lo]; nlinarith) (le_max_left _ _)
                have hy_ge : a_lo ≤ max (s * ρ_star) ‖(ρ_star : ℂ) * w - c / (d (idx m) : ℂ)‖ :=
                  le_trans (by dsimp [a_lo]; linarith [mul_pos hs0 hρs_pos]) (le_max_left _ _)
                have hlog_mvt : ∀ x y : ℝ, a_lo ≤ x → a_lo ≤ y → |Real.log x - Real.log y| ≤ (1 / a_lo) * |x - y| := fun x y hx hy => by
                  wlog hxy : x ≤ y generalizing x y
                  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x hy hx (le_of_not_ge hxy)
                  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) hxy)), neg_sub,
                    abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, ← Real.log_div (by linarith) (by linarith)]
                  have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y) (by linarith : 0 < x))
                  have hb : y / x - 1 = (y - x) / x := by field_simp [show x ≠ 0 by linarith]
                  have hc' : (y - x) / x ≤ (1 / a_lo) * (y - x) := by rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) ha_lo0]; nlinarith
                  linarith
                have hmax_d : |max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖ -
                    max (s * ρ_star) ‖(ρ_star : ℂ) * w - c / (d (idx m) : ℂ)‖| ≤ (s + ‖w‖) * |R_k (idx m) / (d (idx m) : ℝ) - ρ_star| := by
                  have h1 : |s * (R_k (idx m) / (d (idx m) : ℝ)) - s * ρ_star| ≤ (s + ‖w‖) * |R_k (idx m) / (d (idx m) : ℝ) - ρ_star| := by
                    rw [← mul_sub, abs_mul, abs_of_pos hs0]; nlinarith [norm_nonneg w, abs_nonneg (R_k (idx m) / (d (idx m) : ℝ) - ρ_star)]
                  have h2 : |‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖ - ‖(ρ_star : ℂ) * w - c / (d (idx m) : ℂ)‖| ≤
                      (s + ‖w‖) * |R_k (idx m) / (d (idx m) : ℝ) - ρ_star| := by
                    refine (abs_norm_sub_norm_le _ _).trans ?_
                    have hrew : (((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)) - ((ρ_star : ℂ) * w - c / (d (idx m) : ℂ)) =
                        (((R_k (idx m) / (d (idx m) : ℝ) - ρ_star : ℝ) : ℂ) * w) := by push_cast; ring
                    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg (R_k (idx m) / (d (idx m) : ℝ) - ρ_star)]
                  -- Elementary `|max a b - max c d| ≤ max |a - c| |b - d|`!
                  have hmd : ∀ a b c d : ℝ, |max a b - max c d| ≤ max |a - c| |b - d| := fun a b c d => by
                    rw [abs_le]; constructor
                    · have h1 := neg_le_abs (a - c); have h2 := neg_le_abs (b - d)
                      have ha : a - c ≥ -max |a - c| |b - d| := by linarith [le_max_left |a - c| |b - d|]
                      have hb : b - d ≥ -max |a - c| |b - d| := by linarith [le_max_right |a - c| |b - d|]
                      have hmc : max c d ≤ max a b + max |a - c| |b - d| := max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
                      linarith
                    · have ha : a - c ≤ max |a - c| |b - d| := (le_abs_self _).trans (le_max_left _ _)
                      have hb : b - d ≤ max |a - c| |b - d| := (le_abs_self _).trans (le_max_right _ _)
                      have hma : max a b ≤ max c d + max |a - c| |b - d| := max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d])
                      linarith
                  exact (hmd _ _ _ _).trans (max_le h1 h2)
                have hρ2 : |R_k (idx m) / (d (idx m) : ℝ) - ρ_star| < ε * a_lo / (2 * (s + ‖w‖ + 1)) :=
                  lt_of_lt_of_le (by simpa [idx, Real.dist_eq] using hmρ) (min_le_right _ _)
                have hprod_lt : (s + ‖w‖) * |R_k (idx m) / (d (idx m) : ℝ) - ρ_star| < ε * a_lo / 2 := by
                  have := (lt_div_iff₀ (by positivity : 0 < 2 * (s + ‖w‖ + 1))).mp hρ2
                  nlinarith [abs_nonneg (R_k (idx m) / (d (idx m) : ℝ) - ρ_star)]
                have hfin := (hlog_mvt _ _ hx_ge hy_ge).trans (mul_le_mul_of_nonneg_left hmax_d (by positivity))
                have hlt2 : (1 / a_lo) * ((s + ‖w‖) * |R_k (idx m) / (d (idx m) : ℝ) - ρ_star|) < ε / 2 := by
                  have := mul_lt_mul_of_pos_left hprod_lt (by positivity : 0 < 1 / a_lo)
                  rwa [show (1 / a_lo) * (ε * a_lo / 2) = ε / 2 by field_simp [ha_lo0.ne'] ] at this
                linarith
              have hsub_sum : ∀ M : Multiset ℂ,
                  (M.map (fun c => Real.log (max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖))).sum -
                  (M.map (fun c => ψ_cj (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum =
                  (M.map (fun c => Real.log (max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖) - ψ_cj (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum := fun M => by
                induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith
              rw [hsub_sum]
              have habs_s : ∀ M : Multiset ℂ, |(M.map (fun c => Real.log (max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖) - ψ_cj (c / (d (idx m) : ℂ), (P (idx m)).eval c))).sum| ≤
                  (M.map (fun c => |Real.log (max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖) - ψ_cj (c / (d (idx m) : ℂ), (P (idx m)).eval c)|)).sum := fun M => by
                induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (abs_add_le _ _).trans (by linarith)
              have hlt_sum : ((criticalCopies (P (idx m))).map (fun c => |Real.log (max (s * (R_k (idx m) / (d (idx m) : ℝ))) ‖((R_k (idx m) / (d (idx m) : ℝ) : ℝ) : ℂ) * w - c / (d (idx m) : ℂ)‖) - ψ_cj (c / (d (idx m) : ℂ), (P (idx m)).eval c)|)).sum <
                  ((d (idx m) - 1 : ℕ) : ℝ) * ε := by
                have hne_m : (criticalCopies (P (idx m))) ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard; have := hd2 (idx m); omega
                obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hne_m
                obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem hc₀
                rw [hS', Multiset.map_cons, Multiset.sum_cons]
                have h1 := hterm_d c₀ hc₀
                have h2 := Multiset.sum_map_le_sum_map _ _ (s := S') (fun c hc => (hterm_d c (by rw [hS']; exact Multiset.mem_cons_of_mem hc)).le)
                rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h2
                have hcard' : (S'.card : ℝ) + 1 = ((d (idx m) - 1 : ℕ) : ℝ) := by
                  have := congrArg Multiset.card hS'; rw [hcard, Multiset.card_cons] at this; exact_mod_cast this.symm
                nlinarith
              have hmul := mul_lt_mul_of_pos_left ((habs_s _).trans_lt hlt_sum) (inv_pos.mpr hn_p)
              rwa [← mul_assoc, inv_mul_cancel₀ hn_p.ne', one_mul] at hmul
            simpa using hdiff_0.add hlim_cj_main
          -- Upper bound from `prop_3_3_cauchy_jensen_upper`: eventually `≤ 3 * H z / 4`, contradicting `→ H z > 0`!
          have hunif := Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformly_iff_forall_isCompact.mp hglim_Q) (Metric.closedBall w (2 * s)) (isCompact_closedBall w (2 * s))) (H z / 4) (by positivity)
          have hlog_tau0 : Tendsto (fun m => (((d (idx m) - 1 : ℕ) : ℝ)⁻¹) * Real.log (B₀ / (d (idx m) : ℝ) / s)) atTop (𝓝 0) := by
            have hd_i := hd_inf.comp hidx_s.tendsto_atTop
            refine squeeze_zero_norm' (a := fun m => (|Real.log (B₀ / s)| + 2 * Real.sqrt (d (idx m) : ℝ)) / ((d (idx m) - 1 : ℕ) : ℝ)) ?_ ?_
            · filter_upwards [hd_i.eventually (Filter.eventually_gt_atTop 1)] with m hm
              dsimp only [Function.comp_apply] at hm
              have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := by linarith
              have hn_p : (0 : ℝ) < ((d (idx m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_p.le),
                show B₀ / (d (idx m) : ℝ) / s = (B₀ / s) / (d (idx m) : ℝ) by ring,
                Real.log_div (div_pos hB0_pos hs0).ne' hd_p.ne', ← div_eq_inv_mul]
              refine div_le_div_of_nonneg_right ?_ hn_p.le
              have hld : |Real.log (d (idx m) : ℝ)| ≤ 2 * Real.sqrt (d (idx m) : ℝ) := by
                rw [abs_of_nonneg (Real.log_nonneg hm.le)]
                have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hd_p); rw [Real.log_sqrt hd_p.le] at this; linarith
              exact (abs_sub _ _).trans (by linarith)
            · have h1 : Tendsto (fun m => |Real.log (B₀ / s)| / ((d (idx m) - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop ((hd_i.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun m => by
                  dsimp only [Function.comp_apply]; rw [Nat.cast_sub (by have := hd2 (idx m); omega), Nat.cast_one]; ring)
              have h2 : Tendsto (fun m => 2 * Real.sqrt (d (idx m) : ℝ) / ((d (idx m) - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
                refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
                  (show Tendsto (fun m => 4 / Real.sqrt (d (idx m) : ℝ)) atTop (𝓝 0) from tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hd_i))
                filter_upwards [hd_i.eventually (Filter.eventually_gt_atTop 2)] with m hm
                dsimp only [Function.comp_apply] at hm
                have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := by linarith
                have hn_p : (0 : ℝ) < ((d (idx m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
                rw [div_le_div_iff₀ hn_p (Real.sqrt_pos.mpr hd_p)]
                have hsq : Real.sqrt (d (idx m) : ℝ) * Real.sqrt (d (idx m) : ℝ) = (d (idx m) : ℝ) := Real.mul_self_sqrt hd_p.le
                have hsub : ((d (idx m) - 1 : ℕ) : ℝ) = (d (idx m) : ℝ) - 1 := by rw [Nat.cast_sub (by have := hd2 (idx m); omega), Nat.cast_one]
                rw [hsub]; nlinarith
              simpa [add_div] using h1.add h2
          have hdr_1 : Tendsto (fun m => (d (idx m) : ℝ) / ((d (idx m) - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
            have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp (hd_inf.comp hidx_s.tendsto_atTop))).inv₀ (by norm_num)
            rw [sub_zero, inv_one] at h1
            exact h1.congr fun m => by
              have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
              have hn_p : (0 : ℝ) < ((d (idx m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
              dsimp only [Function.comp_apply]
              rw [Nat.cast_sub (by have := hd2 (idx m); omega), Nat.cast_one] at hn_p ⊢; field_simp [hd_p.ne', hn_p.ne']
          have hle_rhs : H z ≤ 3 * H z / 4 := by
            refine le_of_tendsto hcj_lim ?_
            filter_upwards [hunif, hlog_tau0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < H z / 8)), hdr_1.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 5 / 4))] with m hm1 hm2 hm3
            have hd_p : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
            have hcj := prop_3_3_cauchy_jensen_upper (hd2 (idx m)) (hQ_props m).1
              (τ := B₀ / (d (idx m) : ℝ)) (div_pos hB0_pos hd_p) w (s := s) (M := H z / 2) hs0 (by linarith)
              (fun u hu => by
                have h1 : |gQ_lim u - ((d (idx m) : ℝ)⁻¹) * logPos (‖(Q_k (idx m)).eval u‖ / (B₀ / (d (idx m) : ℝ)))| < H z / 4 := by
                  simpa [Real.dist_eq] using hm1 u hu
                linarith [(abs_lt.mp h1).1, hcb_le u hu])
            have h1 : ((d (idx m) : ℝ) / ((d (idx m) - 1 : ℕ) : ℝ)) * (H z / 2) ≤ (5 / 4) * (H z / 2) := by nlinarith
            linarith
          linarith
        rw [← hzero, max_eq_left hH_le0]
    -- Conclude uniform convergence on `closedBall 0 t` via `holder_half_arzela_ascoli_subseq`!
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    by_contra hnot; rw [Filter.not_eventually] at hnot
    have hbad : ∀ n : ℕ, ∃ k ≥ max n N0, ∃ z ∈ Metric.closedBall (0 : ℂ) t, ε ≤ dist (max 0 (H z)) (g_k k z) := fun n => by
      obtain ⟨k, hk, hkz⟩ := Filter.frequently_atTop.mp hnot (max n N0); push_neg at hkz; exact ⟨k, hk, hkz⟩
    let bad : ℕ → ℕ := Nat.rec (hbad 0).choose (fun _ prev => (hbad (prev + 1)).choose)
    have hbad_s : StrictMono bad := strictMono_nat_of_lt_succ fun n => by
      change bad n < (hbad (bad n + 1)).choose; have := le_trans (le_max_left _ N0) (hbad (bad n + 1)).choose_spec.1; omega
    have hbad_N0 : ∀ n, N0 ≤ bad n := fun n => by
      cases n with
      | zero => exact le_trans (le_max_right _ N0) (hbad 0).choose_spec.1
      | succ m => exact le_trans (le_max_right _ N0) (hbad (bad m + 1)).choose_spec.1
    obtain ⟨φ, g_lim, hφ, _, _, _, hlim⟩ := holder_half_arzela_ascoli_subseq (C := 4) (by norm_num)
      (fun n => g_k (bad n)) (fun n => by simp [g_k, (hnorm (bad n)).2.1, logPos]) (fun n => hg_holder (bad n) (hbad_N0 n))
    have hg_lim_eq := hsub_id (bad ∘ φ) g_lim (hbad_s.comp hφ) (fun m => hbad_N0 (φ m)) hlim
    have hunif := Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformly_iff_forall_isCompact.mp hlim) (Metric.closedBall 0 t) (isCompact_closedBall 0 t)) ε hε
    obtain ⟨m, hm⟩ := hunif.exists
    have hbadm : ∃ z ∈ Metric.closedBall (0 : ℂ) t, ε ≤ dist (max 0 (H z)) (g_k (bad (φ m)) z) := by
      cases h : φ m with
      | zero => exact (hbad 0).choose_spec.2
      | succ k => exact (hbad (bad k + 1)).choose_spec.2
    obtain ⟨z, hz, hge⟩ := hbadm
    have hlt := hm z hz
    rw [hg_lim_eq z (closedBall_subset_ball ht1 hz)] at hlt
    exact not_lt_of_ge hge hlt
  -- Combine `hp_close_g` and `hg_unif`!
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg_unif (ε / 2) (half_pos hε), hp_close_g (ε / 2) (half_pos hε)] with k hgk hpk z hz
  rw [Real.dist_eq]
  have h1 : |max 0 (H z) - g_k k z| < ε / 2 := by simpa [Real.dist_eq] using hgk z hz
  have h2 : |((d k : ℝ)⁻¹) * logPos (‖(P k).eval ((d k : ℂ) * z) - A_k k‖ / r_k k) - g_k k z| < ε / 2 := hpk z
  calc |max 0 (H z) - ((d k : ℝ)⁻¹) * logPos (‖(P k).eval ((d k : ℂ) * z) - A_k k‖ / r_k k)|
      = |(max 0 (H z) - g_k k z) - (((d k : ℝ)⁻¹) * logPos (‖(P k).eval ((d k : ℂ) * z) - A_k k‖ / r_k k) - g_k k z)| := by ring_nf
    _ ≤ _ := abs_sub _ _
    _ < ε := by linarith

/-! ### Part 4: Theorem 1.2 Step 1 — Angular Rigidity (`μ = δ_{(u₀, A)}`) & Weak-Subsequence Theorem -/

/-- **Polar-to-Area Conversion for `discAvgSq`:**
    For any `IsSubharmonicPhase w z₀ R` and `0 < t < R`,
    `discAvgSq w z₀ t = (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball z₀ t, w z ^ 2`! -/
lemma discAvgSq_eq_ball_avg {w : ℂ → ℝ} {z₀ : ℂ} {R t : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (ht0 : 0 < t) (htR : t < R) :
    discAvgSq w z₀ t = (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball z₀ t, (w z) ^ 2 := by
  unfold discAvgSq circleMeanSq
  congr 1
  have hcont : ContinuousOn (fun z => (w z) ^ 2) (Metric.closedBall z₀ t) :=
    (hw.continuousOn.mono (closedBall_subset_ball htR)).pow 2
  have hpol := integral_ball_eq_polar z₀ ht0 hcont
  simpa [mul_comm, intervalIntegral.integral_const_mul] using hpol.symm

set_option maxHeartbeats 2400000 in
/-- **Theorem 1.2 Step 1 — Angular Rigidity (`σ = δ_{u₀}`) & Macroscopic Disc-Average Upper Bound:**
    Along any normalized first-inverse-unit sequence `P_k` (`d_k → ∞`, `d_k * D(P_k) → 1`) with
    `f_k → g` locally uniformly on `𝔻`, first singular targets `A_k → A ∈ 𝕋`, and empirical joint
    law converging weakly to `μ` on continuous bounded functions:
    There exists `u₀ ∈ ℂ` with `‖u₀‖ = 1` such that `μ φ = φ (u₀, A)` for EVERY continuous bounded
    `φ : ℂ × ℂ → ℝ`! -/
theorem thm_1_2_step1_angular_rigidity
    (d : ℕ → ℕ) (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A_k c_k : ℕ → ℂ) (g : ℂ → ℂ) (A : ℂ)
    (hd2 : ∀ k, 2 ≤ d k) (hd_inf : Tendsto (fun k => (d k : ℝ)) atTop atTop)
    (hnorm : ∀ k, IsNormalized (d k) (P k))
    (hinv : ∀ k, IsFirstInverseBranch (P k) (f k) 1)
    (hsing : ∀ k, IsFirstSingularTarget (P k) (f k) 1 (A_k k) (c_k k))
    (hD_lim : Tendsto (fun k => (d k : ℝ) * dualSmaleD0 (P k)) atTop (𝓝 1))
    (hflim : TendstoLocallyUniformlyOn f g atTop (Metric.ball 0 1))
    (hAk_lim : Tendsto A_k atTop (𝓝 A))
    (μ : (ℂ × ℂ → ℝ) → ℝ)
    (hweak : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      Tendsto (fun k => (((d k - 1 : ℕ) : ℝ)⁻¹) *
        ((criticalCopies (P k)).map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum)
        atTop (𝓝 (μ φ))) :
    ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧
      ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) → μ φ = φ (u₀, A) := by
  -- Step 1: Support concentration on `𝕋 × {A}` from `thm_1_2_subseq_q_ge_one_and_support_T_A`!
  obtain ⟨_, C_box0, hCbox0_pos, hev_box0, hsupp0⟩ :=
    thm_1_2_subseq_q_ge_one_and_support_T_A d P f A_k c_k g A 1 hd2 hd_inf hnorm hinv hsing hD_lim hflim hAk_lim μ hweak
  set C_box : ℝ := max C_box0 1
  have hCbox1 : 1 ≤ C_box := le_max_right _ _
  have hev_box : ∀ᶠ k in atTop, ∀ c ∈ criticalCopies (P k), ‖c / (d k : ℂ)‖ ≤ C_box ∧ ‖(P k).eval c‖ ≤ C_box :=
    hev_box0.mono fun k hk c hc => ⟨(hk c hc).1.trans (le_max_left _ _), (hk c hc).2.trans (le_max_left _ _)⟩
  have hsupp_TA : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      (∀ p ∈ Metric.closedBall (0 : ℂ) C_box ×ˢ Metric.closedBall (0 : ℂ) C_box, 0 ≤ φ p) →
      (∀ u : ℂ, ‖u‖ = 1 → φ (u, A) = 0) → μ φ = 0 := fun φ hφ hbdd hnn hTA =>
    hsupp0 rfl φ hφ hbdd (fun p hp => hnn p ⟨Metric.closedBall_subset_closedBall (le_max_left _ _) hp.1,
      Metric.closedBall_subset_closedBall (le_max_left _ _) hp.2⟩) hTA
  -- Step 2: Linearity, positivity, and holomorphic potential `L_hol` on `ball 0 1`!
  have hμ_add : ∀ φ ψ, Continuous φ → Continuous ψ → (∃ M, ∀ p, |φ p| ≤ M) → (∃ M, ∀ p, |ψ p| ≤ M) →
      μ (fun p => φ p + ψ p) = μ φ + μ ψ := fun φ ψ hφ hψ hM1 hM2 => by
    have h1 := hweak (fun p => φ p + ψ p) (hφ.add hψ)
      (let ⟨M1, h1⟩ := hM1; let ⟨M2, h2⟩ := hM2; ⟨M1 + M2, fun p => (abs_add_le _ _).trans (add_le_add (h1 p) (h2 p))⟩)
    have h2 := (hweak φ hφ hM1).add (hweak ψ hψ hM2)
    refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
    rw [← mul_add]; congr 1
    have hs : ∀ M : Multiset ℂ, (M.map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum +
        (M.map (fun c => ψ (c / (d k : ℂ), (P k).eval c))).sum =
        (M.map (fun c => φ (c / (d k : ℂ), (P k).eval c) + ψ (c / (d k : ℂ), (P k).eval c))).sum := fun M => by
      induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp [← ih]; ring
    exact hs _
  have hμ_smul : ∀ (r : ℝ) φ, Continuous φ → (∃ M, ∀ p, |φ p| ≤ M) → μ (fun p => r * φ p) = r * μ φ := fun r φ hφ hM => by
    have h1 := hweak (fun p => r * φ p) (continuous_const.mul hφ)
      (let ⟨M, hM⟩ := hM; ⟨|r| * M, fun p => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM p) (abs_nonneg r)⟩)
    have h2 := (hweak φ hφ hM).const_mul r
    refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
    have hs : ∀ M : Multiset ℂ, (M.map (fun c => r * φ (c / (d k : ℂ), (P k).eval c))).sum =
        r * (M.map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum := fun M => by
      induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih, mul_add]
    rw [hs]; ring
  have hμ_mono : ∀ φ, Continuous φ → (∃ M, ∀ p, |φ p| ≤ M) →
      (∀ p ∈ Metric.closedBall (0 : ℂ) C_box ×ˢ Metric.closedBall (0 : ℂ) C_box, 0 ≤ φ p) → 0 ≤ μ φ := fun φ hφ hM hnn => by
    refine ge_of_tendsto (hweak φ hφ hM) ?_
    filter_upwards [hev_box] with k hkb
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Multiset.sum_nonneg fun y hy => ?_)
    rcases Multiset.mem_map.mp hy with ⟨c, hc, rfl⟩
    exact hnn _ ⟨mem_closedBall_zero_iff.mpr (hkb c hc).1, mem_closedBall_zero_iff.mpr (hkb c hc).2⟩
  have hμ_one : μ (fun _ => 1) = 1 := by
    have h1 := hweak (fun _ => 1) continuous_const ⟨1, fun _ => by simp⟩
    have heq : ∀ k, (((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun _ => (1 : ℝ))).sum = 1 := fun k => by
      have hdeg' : (P k).derivative.natDegree = d k - 1 := by
        exact natDegree_derivative_eq_sub_one (hd2 k) (hnorm k).1
      have hcard : (criticalCopies (P k)).card = d k - 1 := by
        dsimp [criticalCopies]; rw [(IsAlgClosed.splits (P k).derivative).natDegree_eq_card_roots.symm, hdeg']
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, hcard]
      exact inv_mul_cancel₀ (Nat.cast_pos.mpr (by have := hd2 k; omega)).ne'
    simp_rw [heq] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨hσ_add, hσ_smul, hσ_mono, hσ_one, hμ_eq_σ, hL_diff, hL0, hL_re, hdL0_norm⟩ :=
    source_marginal_potential_holomorphic C_box hCbox1 A μ hμ_add hμ_smul hμ_mono hμ_one hsupp_TA
  let clamp1 : ℂ → ℂ := fun z => ((C_box / max ‖z‖ C_box : ℝ) : ℂ) * z
  let σ : (ℂ → ℝ) → ℝ := fun ψ => μ (fun p => ψ (clamp1 p.1))
  let invSafe : ℂ → ℂ := fun u => star u / ((max (‖u‖ ^ 2) 1 : ℝ) : ℂ)
  let logSafe : ℂ → ℂ → ℂ := fun z u => Complex.log (1 - z * invSafe u)
  let L_hol : ℂ → ℂ := fun z => ⟨σ (fun u => (logSafe z u).re), σ (fun u => (logSafe z u).im)⟩
  let H : ℂ → ℝ := fun z => σ (fun u => Real.log ‖1 - z * invSafe u‖)
  -- Step 3: Choose regular levels `r_k ∈ (1 - 1 / (k + 2), 1)` and apply `thm_1_2_subseq_sharp_lower` (`δ := 1 / 8`, `J := 2`)!
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hD_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  have hex_rk : ∀ m : ℕ, ∃ r ∈ Set.Ioo (1 - 1 / ((m : ℝ) + 2)) 1,
      ∀ c ∈ criticalPoints (P (N0 + m)), ‖(P (N0 + m)).eval c - A_k (N0 + m)‖ ≠ r := fun m =>
    exists_regular_level_in_Ioo (hd2 (N0 + m)) (hnorm (N0 + m)) (A_k (N0 + m)) (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity])
  choose r_m hr_m_Ioo hr_m_reg using hex_rk
  have hr_m_01 : ∀ m, 0 < r_m m ∧ r_m m < 1 := fun m => by
    have h1 := (hr_m_Ioo m).1; have h2 := (hr_m_Ioo m).2
    have hle : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact ⟨by linarith, h2⟩
  have hr_m_lim : Tendsto r_m atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun m => (hr_m_Ioo m).1.le) (fun m => (hr_m_Ioo m).2.le)
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    rw [sub_zero] at h1; exact h1.congr fun m => by push_cast; ring
  have hshiftN0 : Tendsto (fun m => N0 + m) atTop atTop :=
    (tendsto_add_atTop_nat N0).congr (fun m => add_comm _ _)
  have hflim_shift : TendstoLocallyUniformlyOn (fun m => f (N0 + m)) g atTop (Metric.ball 0 1) := by
    intro u hu x hx
    obtain ⟨t, ht, htu⟩ := hflim u hu x hx
    exact ⟨t, ht, hshiftN0.eventually htu⟩
  obtain ⟨A', Ψ, ξ_m, _, hAk_lim', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUk_all, hκ_low, _⟩ :=
    thm_1_2_subseq_sharp_lower (fun m => d (N0 + m)) (fun m => P (N0 + m)) (fun m => f (N0 + m))
      (fun m => A_k (N0 + m)) (fun m => c_k (N0 + m)) g 2 (by norm_num)
      (fun m => hd2 _) (hd_inf.comp hshiftN0) (fun m => hnorm _)
      (fun m => hinv _) (fun m => hsing _) (fun m => (hN0 (N0 + m) (Nat.le_add_right N0 m)).le)
      hflim_shift r_m hr_m_01 hr_m_lim (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 4)
  have hA'_eq : A' = A := tendsto_nhds_unique hAk_lim' (hAk_lim.comp hshiftN0)
  subst A'
  -- Define shifted sequences `b_m, U_m, V_m, K_m, p_m, n_m`!
  let b_m : ℕ → ℂ := fun m => f (N0 + m) (((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m))
  let p₀_m : ℕ → ℂ := fun m => f (N0 + m) (((1 - r_m m / 2 : ℝ) : ℂ) * A_k (N0 + m))
  let U_m : ℕ → Set ℂ := fun m => connectedComponentIn ((P (N0 + m)).eval ⁻¹' Metric.ball (A_k (N0 + m)) (r_m m)) (p₀_m m)
  let V_m : ℕ → Set ℂ := fun m => connectedComponentIn ((P (N0 + m)).eval ⁻¹' Metric.ball (A_k (N0 + m)) (1 / 8)) (Ψ (Real.log (1 / (1 / 8)) + 1))
  let K_m : ℕ → Multiset ℂ := fun m => (criticalCopies (P (N0 + m))).filter (fun c => c ∈ V_m m)
  have hbm_lim : Tendsto b_m atTop (𝓝 0) := by
    have harg : Tendsto (fun m => ((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => ((1 - r_m m : ℝ) : ℂ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m => 1 - r_m m) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_m_lim
        have hc := (Complex.continuous_ofReal.tendsto 0).comp h0
        rw [Complex.ofReal_zero] at hc; exact hc
      simpa using h1.mul (hAk_lim.comp hshiftN0)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hflim.differentiableOn (Eventually.of_forall fun k => (hinv k).2.1) isOpen_ball
    have hg0 : g 0 = 0 := tendsto_nhds_unique (hflim.tendsto_at (mem_ball_self zero_lt_one)) (by simp_rw [(hinv _).2.2.1]; exact tendsto_const_nhds)
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hflim (Metric.closedBall 0 (1 / 2))
      (closedBall_subset_ball (by norm_num)) (isCompact_closedBall 0 (1 / 2))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δg, hδg, hbg⟩ := Metric.continuousAt_iff.mp (hg_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))) (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((harg.eventually (Metric.ball_mem_nhds 0 (lt_min hδg (by norm_num : (0 : ℝ) < 1 / 2)))).and
      (hshiftN0.eventually (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))))
    refine ⟨M, fun m hm => ?_⟩; rcases hM m hm with ⟨ha, hf⟩
    have h1 : ‖g (((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m)) - b_m m‖ < ε / 2 := by
      simpa [b_m, dist_eq_norm] using hf _ (ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) ha))
    have h2 : ‖g (((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m))‖ < ε / 2 := by
      simpa [dist_eq_norm, hg0] using hbg (Metric.ball_subset_ball (min_le_left _ _) ha)
    rw [dist_zero_right]; calc ‖b_m m‖ = ‖g _ - (g _ - b_m m)‖ := by ring_nf
      _ ≤ ‖g _‖ + ‖g _ - b_m m‖ := norm_sub_le _ _
      _ < ε := by linarith
  have hP'bm_lim : Tendsto (fun m => ‖(P (N0 + m)).derivative.eval (b_m m)‖) atTop (𝓝 1) := by
    -- By `convDomain`, `P_m' → F'` locally uniformly near `0` with `F'(0) = 1`!
    -- Even simpler: `f_m'(w) = 1 / P_m'(f_m w)` on `𝔻` and `f_m' → g'` locally uniformly on `𝔻` with `g'(0) = 1`!
    have hf_d : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1) := fun k => (hinv k).2.1
    have hf'_lim : TendstoLocallyUniformlyOn (fun m => deriv (f (N0 + m))) (deriv g) atTop (Metric.ball 0 1) :=
      tendstoLocallyUniformlyOn_deriv isOpen_ball (fun m => hf_d (N0 + m)) hflim_shift
    have hf'0 : ∀ k, deriv (f k) 0 = 1 := fun k => by
      have h1 := ((P k).hasDerivAt (f k 0)).comp (0 : ℂ) (((hinv k).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt)
      have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 0 := (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (hinv k).2.2.2.1)
      simpa [(hinv k).2.2.1, (hnorm k).2.2] using h1.unique hid
    have hg'0 : deriv g 0 = 1 := tendsto_nhds_unique (hf'_lim.tendsto_at (mem_ball_self zero_lt_one)) (by simp_rw [hf'0]; exact tendsto_const_nhds)
    have harg : Tendsto (fun m => ((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => ((1 - r_m m : ℝ) : ℂ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m => 1 - r_m m) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_m_lim
        have hc := (Complex.continuous_ofReal.tendsto 0).comp h0
        rw [Complex.ofReal_zero] at hc; exact hc
      simpa using h1.mul (hAk_lim.comp hshiftN0)
    have hfm'_to1 : Tendsto (fun m => deriv (f (N0 + m)) (((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m))) atTop (𝓝 1) := by
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hf'_lim
        (Metric.closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num)) (isCompact_closedBall 0 (1 / 2))
      have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hflim.differentiableOn (Eventually.of_forall hf_d) isOpen_ball
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δg, hδg, hbg⟩ := Metric.continuousAt_iff.mp ((hg_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))) (ε / 2) (half_pos hε)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((harg.eventually (Metric.ball_mem_nhds 0 (lt_min hδg (by norm_num : (0 : ℝ) < 1 / 2)))).and
        (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)))
      refine ⟨M, fun m hm => ?_⟩; rcases hM m hm with ⟨ha, hf'⟩
      have h1 : ‖deriv g (((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m)) - deriv (f (N0 + m)) (((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m))‖ < ε / 2 := by
        simpa [dist_eq_norm] using hf' _ (ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) ha))
      have h2 : ‖deriv g (((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m)) - 1‖ < ε / 2 := by
        simpa [dist_eq_norm, hg'0] using hbg (Metric.ball_subset_ball (min_le_left _ _) ha)
      rw [dist_eq_norm]; calc _ = ‖(deriv (f (N0 + m)) _ - deriv g _) + (deriv g _ - 1)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < ε := by rw [norm_sub_rev] at h1; linarith
    have hP'_eq : ∀ m, (P (N0 + m)).derivative.eval (b_m m) = (deriv (f (N0 + m)) (((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m)))⁻¹ := fun m => by
      have hwB : ((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hr_m_01 m).2]), (hsing (N0 + m)).1, mul_one]; linarith [(hr_m_01 m).1]
      have h1 := ((P (N0 + m)).hasDerivAt (b_m m)).comp (((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m))
        (((hinv (N0 + m)).2.1.differentiableAt (isOpen_ball.mem_nhds hwB)).hasDerivAt)
      have hid : HasDerivAt (fun u => (P (N0 + m)).eval (f (N0 + m) u)) 1 (((1 - r_m m : ℝ) : ℂ) * A_k (N0 + m)) :=
        (hasDerivAt_id _).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hwB) (hinv (N0 + m)).2.2.2.1)
      exact eq_inv_of_mul_eq_one_left (h1.unique hid)
    have h1 := (continuous_norm.tendsto (1 : ℂ)).comp (by simpa only [inv_one] using hfm'_to1.inv₀ one_ne_zero)
    rw [norm_one] at h1
    exact h1.congr fun m => by dsimp only [Function.comp_apply]; rw [hP'_eq m]
  -- Step 4: For EVERY `t ∈ (0, 1 / 8)`, prove `t ^ 2 / 4 ≤ (π t²)⁻¹ ∫_{ball 0 t} ((L_hol z).re)² dA`!
  have havg_ge : ∀ t : ℝ, 0 < t → t < 1 / 8 →
      t ^ 2 / 4 ≤ (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) t, ((L_hol z).re) ^ 2 := by
    intro t ht0 ht18
    have ht14 : t < 1 / 4 := by linarith
    -- Show `t² / 4 - ε ≤ (π t²)⁻¹ ∫_{ball 0 t} ((L_hol z).re)² dA` for every `ε > 0`!
    suffices ∀ ε > 0, t ^ 2 / 4 - ε ≤ (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) t, ((L_hol z).re) ^ 2 by
      by_contra hlt; push_neg at hlt
      linarith [this ((t ^ 2 / 4 - (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) t, ((L_hol z).re) ^ 2) / 2) (by linarith)]
    intro ε hε
    -- Macroscopic phases on `ball (b_m / d_m) (3 * t / 2)`!
    let p_m : ℕ → ℂ → ℝ := fun m z =>
      ((d (N0 + m) : ℝ)⁻¹) * logPos (‖(P (N0 + m)).eval ((d (N0 + m) : ℂ) * z) - A_k (N0 + m)‖ / r_m m)
    let u_m : ℕ → ℂ → ℝ := fun m z =>
      if z ∈ U_m m then ((K_m m).map (fun c => -Real.log ‖(ξ_m m z - ξ_m m c) / (ξ_m m z + star (ξ_m m c))‖)).sum else 0
    let n_m : ℕ → ℂ → ℝ := fun m z => ((d (N0 + m) : ℝ)⁻¹) * u_m m ((d (N0 + m) : ℂ) * z)
    -- Lower bound `(a_m * κ_m) * t ^ 2 / 4 ≤ discAvgSq (p_m m) (b_m / d_m) t + discAvgSq (n_m m) (b_m / d_m) t` via `lemma_4_1_c_acf_monotone_and_lower` + `lemma_4_1_c_disc_avg_lower`!
    -- Upper bound `discAvgSq (p_m m) (b_m / d_m) t → (π t²)⁻¹ ∫_{ball 0 t} (max 0 (H z))² dA` (from `prop_3_3_p_k_tendsto_H_pos`)
    -- and `limsup discAvgSq (n_m m) (b_m / d_m) t ≤ (π t²)⁻¹ ∫_{ball 0 t} (max 0 (-H z))² dA` (from `greenSum_le_log_markov_div_deriv` + `deriv_log_negPart_L2_limsup`)!
    -- Apply `deriv_log_negPart_L2_limsup` with `C_M := 16 * Real.cosh 2`!
    let C_M : ℝ := 16 * Real.cosh 2
    have hCM_pos : 0 < C_M := by dsimp [C_M]; positivity
    have hL2_up := deriv_log_negPart_L2_limsup (fun m => d (N0 + m)) (fun m => P (N0 + m)) (fun m => f (N0 + m)) A C_M hCM_pos
      (fun m => hd2 _) (hd_inf.comp hshiftN0) (fun m => hnorm _) (fun m => hinv _)
      (hD_lim.comp hshiftN0) C_box hCbox1 (hshiftN0.eventually hev_box)
      μ (fun φ hφ hbdd => (hweak φ hφ hbdd).comp hshiftN0) hsupp_TA b_m hbm_lim ht0 ht14 (ε / 4) (by positivity)
    set t' : ℝ := (t + 1 / 4) / 2
    have ht'_gt : t < t' := by dsimp [t']; linarith
    have ht'_lt1 : t' < 1 := by dsimp [t']; linarith
    have hp_unif := prop_3_3_p_k_tendsto_H_pos (fun m => d (N0 + m)) (fun m => P (N0 + m)) (fun m => f (N0 + m))
      (fun m => A_k (N0 + m)) r_m A (fun m => hd2 _) (hd_inf.comp hshiftN0) (fun m => hnorm _)
      (fun m => hinv _) (fun m => (hsing _).1) hr_m_01 hr_m_lim (hD_lim.comp hshiftN0)
      C_box hCbox1 (hshiftN0.eventually hev_box) μ
      (fun φ hφ hbdd => (hweak φ hφ hbdd).comp hshiftN0) hsupp_TA (by linarith : 0 < t') ht'_lt1
    -- Pick a single large `m` satisfying ALL eventual bounds!
    -- Bound on `max 0 (H z)` on `closedBall 0 t'` (continuous since `H z = (L_hol z).re`):
    have hH_eq_Lre : ∀ z ∈ Metric.ball (0 : ℂ) 1, H z = (L_hol z).re := fun z hz => (hL_re z hz).symm
    have hH_cont : ContinuousOn H (Metric.closedBall 0 t') :=
      (Complex.continuous_re.comp_continuousOn (hL_diff.continuousOn.mono (closedBall_subset_ball ht'_lt1))).congr
        (fun z hz => hH_eq_Lre z (closedBall_subset_ball ht'_lt1 hz))
    have hmax_H_cont : ContinuousOn (fun z => max 0 (H z)) (Metric.closedBall 0 t') :=
      fun z hz => Filter.Tendsto.max continuousWithinAt_const (hH_cont z hz)
    have hmax_negH_cont : ContinuousOn (fun z => max 0 (-H z)) (Metric.closedBall 0 t') :=
      fun z hz => Filter.Tendsto.max continuousWithinAt_const (hH_cont.neg z hz)
    obtain ⟨zH, _, hzH⟩ := (isCompact_closedBall (0 : ℂ) t').exists_isMaxOn (nonempty_closedBall.mpr (by linarith)) hmax_H_cont
    let M_p : ℝ := max (max 0 (H zH)) 1
    have hMp_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    -- Choose `r_s ∈ (0, t' - t)` so `M_p² * ((t + r_s)² - t²) / t² < ε / 8`!
    have hlim_rs : Tendsto (fun r : ℝ => M_p ^ 2 * ((t + r) ^ 2 - t ^ 2) / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => M_p ^ 2 * ((t + r) ^ 2 - t ^ 2) / t ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨r_s, hrs0, hrs_lt, hrs_small⟩ : ∃ r_s : ℝ, 0 < r_s ∧ r_s < t' - t ∧ M_p ^ 2 * ((t + r_s) ^ 2 - t ^ 2) / t ^ 2 < ε / 8 := by
      obtain ⟨r, h1, h2⟩ := ((hlim_rs.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).and (Ioo_mem_nhdsGT (sub_pos.mpr ht'_gt))).exists
      exact ⟨r, h2.1, h2.2, h1⟩
    have hbd_lim : Tendsto (fun m => b_m m / (d (N0 + m) : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 := ((continuous_norm.tendsto 0).comp hbm_lim).div_atTop (hd_inf.comp hshiftN0)
      exact h1.congr fun m => by simp [norm_div, Complex.norm_natCast]
    set η_s : ℝ := min (ε / (4 * (t ^ 2 + 1))) (1 / 4)
    have hηs0 : 0 < η_s := lt_min (by positivity) (by norm_num)
    have ha_lim : Tendsto (fun m => ‖(P (N0 + m)).derivative.eval (b_m m)‖ / r_m m) atTop (𝓝 1) := by
      have h1 := hP'bm_lim.div hr_m_lim one_ne_zero; rw [div_one] at h1; exact h1
    -- Extract a single `m` where EVERY condition holds simultaneously!
    have hev_m : ∀ᶠ m in atTop,
        (HasNoHoles (U_m m) ∧ DifferentiableOn ℂ (ξ_m m) (U_m m) ∧ BijOn (ξ_m m) (U_m m) rightHalfPlane ∧ V_m m ⊆ U_m m ∧
          Tendsto (fun z => ((((r_m m : ℂ) * A_k (N0 + m)) / ((P (N0 + m)).eval z - (P (N0 + m)).eval (b_m m))) - (1 / 2 : ℂ)) / ξ_m m z)
            (𝓝[U_m m] (b_m m)) (𝓝 1)) ∧
        (1 - η_s ≤ (((K_m m).map (fun c => 2 * (ξ_m m c).re)).sum) * (‖(P (N0 + m)).derivative.eval (b_m m)‖ / r_m m)) ∧
        (1 - η_s < ‖(P (N0 + m)).derivative.eval (b_m m)‖ / r_m m) ∧
        (‖b_m m / (d (N0 + m) : ℂ)‖ < min r_s (1 / 16)) ∧
        (‖b_m m‖ < 1) ∧ (16 < (d (N0 + m) : ℝ)) ∧
        ((d (N0 + m) : ℝ) * dualSmaleD0 (P (N0 + m)) < 3 / 2) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) t', |max 0 (H z) - p_m m z| < min 1 (ε / (32 * M_p))) ∧
        ((Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (b_m m / (d (N0 + m) : ℂ)) t,
          (max 0 (((d (N0 + m) : ℝ)⁻¹) * Real.log (C_M * (d (N0 + m) : ℝ)) -
            ((d (N0 + m) : ℝ)⁻¹) * Real.log ‖(P (N0 + m)).derivative.eval ((d (N0 + m) : ℂ) * z)‖)) ^ 2 ≤
          ((Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) t, (max 0 (-H z)) ^ 2) + ε / 4) := by
      filter_upwards [hUk_all, hκ_low η_s hηs0, ha_lim.eventually (Ioi_mem_nhds (by linarith : 1 - η_s < 1)),
        hbd_lim.eventually (Metric.ball_mem_nhds (0 : ℂ) (lt_min hrs0 (by norm_num : (0 : ℝ) < 1 / 16))),
        hbm_lim.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
        (hd_inf.comp hshiftN0).eventually (Filter.eventually_gt_atTop 16),
        (hD_lim.comp hshiftN0).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)),
        Metric.tendstoUniformlyOn_iff.mp hp_unif (min 1 (ε / (32 * M_p))) (lt_min zero_lt_one (by positivity)),
        hL2_up] with m hU hκ ha hbd hbm1 hd16 hD32 hp_c hL2
      exact ⟨⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1⟩, hκ, ha, mem_ball_zero_iff.mp hbd,
        mem_ball_zero_iff.mp hbm1, hd16, hD32, fun z hz => by simpa only [p_m, Real.dist_eq] using hp_c z hz, hL2⟩
    obtain ⟨m, ⟨hUm_nh, hξm_d, hξm_b, hVm_sub, hξm_as⟩, hκ, ha, hbd_s, hbm1, hd16, hD32, hp_close, hL2_m⟩ := hev_m.exists
    let k := N0 + m
    have hd_pos : (0 : ℝ) < (d k : ℝ) := by linarith
    -- Check `K_m m` is disjoint from `ball (b_m m) (3 * t / 2 * d k)` (every `c ∈ K_m m` has `‖c‖ ≥ (7 / 8) / (3 / 2) * d k = 7 / 12 * d k`!)
    have hc_far : ∀ c ∈ K_m m, (1 / 2 : ℝ) * (d k : ℝ) ≤ ‖c‖ := fun c hc => by
      have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
      have hc_crit : (P k).derivative.eval c = 0 := (Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc).1
      have hcV : c ∈ V_m m := (Multiset.mem_filter.mp hc).2
      have hPc_ge : 7 / 8 < ‖(P k).eval c‖ := by
        have h1 : ‖(P k).eval c - A_k k‖ < 1 / 8 := by simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset ((P k).eval ⁻¹' Metric.ball (A_k k) (1 / 8)) _ hcV
        have htri := norm_sub_norm_le (A_k k) ((P k).eval c); rw [(hsing k).1, norm_sub_rev] at htri; linarith
      have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter (hnorm k) (hinv k) hc_crit)
      have hsec : ‖(P k).eval c‖ / ‖c‖ ≤ dualSmaleD0 (P k) := by
        have := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).2.2.2.2 c hc_crit
        simpa [secantRatio, (hnorm k).2.1, (hnorm k).2.2, dualSmaleD0] using this
      have h1 : ‖(P k).eval c‖ ≤ dualSmaleD0 (P k) * ‖c‖ := (div_le_iff₀ hc_pos).mp hsec
      nlinarith
    have hK_disj : ∀ c ∈ K_m m, c ∉ Metric.ball (b_m m) ((3 * t / 2) * (d k : ℝ)) := fun c hc hmem => by
      have h1 : ‖c - b_m m‖ < (3 * t / 2) * (d k : ℝ) := by simpa [mem_ball, dist_eq_norm] using hmem
      have htri := norm_sub_norm_le c (b_m m)
      have h2 := hc_far c hc
      nlinarith
    -- Check `b_m m ∈ frontier (U_m m)`!
    have hP_bm : (P k).eval (b_m m) = ((1 - r_m m : ℝ) : ℂ) * A_k k := (hinv k).2.2.2.1 _ (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hr_m_01 m).2]), (hsing k).1, mul_one]; linarith [(hr_m_01 m).1])
    have hbm_fr : b_m m ∈ frontier (U_m m) := by
      have hnotU : b_m m ∉ U_m m := fun hU => by
        have hlt : ‖(P k).eval (b_m m) - A_k k‖ < r_m m := by simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset ((P k).eval ⁻¹' Metric.ball (A_k k) (r_m m)) _ hU
        rw [hP_bm] at hlt
        have hsub : ((1 - r_m m : ℝ) : ℂ) * A_k k - A_k k = -((r_m m : ℂ) * A_k k) := by push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_m_01 m).1.le, (hsing k).1, mul_one] at hlt
        exact lt_irrefl _ hlt
      refine ⟨?_, by rwa [hUm_nh.1.interior_eq]⟩
      rw [Metric.mem_closure_iff]; intro ρ hρ
      have hfc := (hinv k).2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (show ((1 - r_m m : ℝ) : ℂ) * A_k k ∈ Metric.ball (0 : ℂ) 1 by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hr_m_01 m).2]), (hsing k).1, mul_one]; linarith [(hr_m_01 m).1]))
      obtain ⟨δf, hδf, hbf⟩ := Metric.continuousAt_iff.mp hfc ρ hρ
      let s_t : ℝ := min (δf / 2) (r_m m / 2)
      have hst0 : 0 < s_t := lt_min (half_pos hδf) (half_pos (hr_m_01 m).1)
      have hst_le : s_t ≤ r_m m / 2 := min_le_right _ _
      set w_s : ℂ := ((1 - r_m m + s_t : ℝ) : ℂ) * A_k k
      refine ⟨f k w_s, ?_, by
        rw [dist_comm]; refine hbf ?_
        rw [dist_eq_norm]; dsimp [w_s]
        have hsub : ((1 - r_m m + s_t : ℝ) : ℂ) * A_k k - ((1 - r_m m : ℝ) : ℂ) * A_k k = (s_t : ℂ) * A_k k := by push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hst0.le, (hsing k).1, mul_one]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδf)⟩
      -- `f k w_s ∈ U_m m` by connecting along `t ∈ [s_t, r_m m / 2]` to `p₀_m m`!
      let γ : ℝ → ℂ := fun u => f k (((1 - r_m m + u : ℝ) : ℂ) * A_k k)
      have hγ_c : ContinuousOn γ (Set.Icc s_t (r_m m / 2)) :=
        (hinv k).2.1.continuousOn.comp ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const).continuousOn
          (fun u hu => by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.1, (hr_m_01 m).2]), (hsing k).1, mul_one]
            linarith [hu.2, (hr_m_01 m).1])
      have hγ_pre : γ '' Set.Icc s_t (r_m m / 2) ⊆ (P k).eval ⁻¹' Metric.ball (A_k k) (r_m m) := by
        rintro _ ⟨u, hu, rfl⟩
        rw [mem_preimage, mem_ball, dist_eq_norm]
        rw [(hinv k).2.2.2.1 _ (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.1, (hr_m_01 m).2]), (hsing k).1, mul_one]; linarith [hu.2, (hr_m_01 m).1])]
        have hsub : ((1 - r_m m + u : ℝ) : ℂ) * A_k k - A_k k = -(((r_m m - u : ℝ) : ℂ) * A_k k) := by push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2, (hr_m_01 m).1]), (hsing k).1, mul_one]; linarith [hu.1]
      exact ((convex_Icc s_t (r_m m / 2)).isPreconnected.image γ hγ_c).subset_connectedComponentIn
        ⟨r_m m / 2, ⟨hst_le, le_rfl⟩, by dsimp [γ, p₀_m]; congr 2; push_cast; ring⟩ hγ_pre ⟨s_t, ⟨le_rfl, hst_le⟩, rfl⟩
    -- Apply `greenSum_isSubharmonicPhase` to `u_m m` on `ball (b_m m) ((3 * t / 2) * d k)`!
    have hp₀_ball : (P k).eval (p₀_m m) ∈ Metric.ball (A_k k) (r_m m) := by
      have hwB : ((1 - r_m m / 2 : ℝ) : ℂ) * A_k k ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hr_m_01 m).2]), (hsing k).1, mul_one]; linarith [(hr_m_01 m).1]
      rw [(hinv k).2.2.2.1 _ hwB, mem_ball, dist_eq_norm]
      have hsub : ((1 - r_m m / 2 : ℝ) : ℂ) * A_k k - A_k k = -(((r_m m / 2 : ℝ) : ℂ) * A_k k) := by push_cast; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos (hr_m_01 m).1).le, (hsing k).1, mul_one]
      exact half_lt_self (hr_m_01 m).1
    obtain ⟨hu_phase, hu_bdry⟩ := greenSum_isSubharmonicPhase (hd2 k) (hnorm k) (hr_m_01 m).1 hp₀_ball (hr_m_reg m)
      hξm_d hξm_b (K_m m) (fun c hc => hVm_sub (Multiset.mem_filter.mp hc).2) (by positivity) hK_disj
    obtain ⟨δ₂, h₂_raw, hδ₂_pos, hδ₂_sub, hh₂_cd, hh₂_0, hh₂_max, hh₂_grad⟩ :=
      hu_bdry (b_m m) ⟨hbm_fr, mem_ball_self (by positivity)⟩
    have hgrad_h2 := hh₂_grad (hsing k).1 hP_bm hξm_as
    -- Scale `p_m m` and `n_m m` on `ball (b_m m / d k) (3 * t / 2)`!
    have hp_phase : IsSubharmonicPhase (p_m m) (b_m m / (d k : ℂ)) (3 * t / 2) := by
      have hraw := isSubharmonicPhase_log_norm_pos (z₀ := b_m m / (d k : ℂ)) (R := 3 * t / 2)
        (H := fun z => ((P k).eval ((d k : ℂ) * z) - A_k k) / (r_m m : ℂ))
        ((((P k).differentiable.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id) (mapsTo_univ _ _)).sub (differentiableOn_const _)).div_const _)
      have hsc := hraw.const_mul (inv_pos.mpr hd_pos)
      have heq : (fun z => ((d k : ℝ)⁻¹) * max (Real.log ‖((P k).eval ((d k : ℂ) * z) - A_k k) / (r_m m : ℂ)‖) 0) = p_m m := by
        ext z; dsimp [p_m, logPos]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr_m_01 m).1.le, max_comm]
      rwa [heq] at hsc
    have hn_phase : IsSubharmonicPhase (n_m m) (b_m m / (d k : ℂ)) (3 * t / 2) := by
      have hcomp := (hu_phase.comp_mul_real hd_pos).const_mul (inv_pos.mpr hd_pos)
      rwa [mul_div_cancel_right₀ (3 * t / 2) hd_pos.ne'] at hcomp
    have hdisj : ∀ z ∈ Metric.ball (b_m m / (d k : ℂ)) (3 * t / 2), p_m m z * n_m m z = 0 := fun z _ => by
      by_cases hmem : (d k : ℂ) * z ∈ U_m m
      · have hlt : ‖(P k).eval ((d k : ℂ) * z) - A_k k‖ < r_m m := by simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset ((P k).eval ⁻¹' Metric.ball (A_k k) (r_m m)) _ hmem
        have hp0 : p_m m z = 0 := by
          dsimp [p_m, logPos]; rw [max_eq_left (by
            by_cases h0 : ‖(P k).eval ((d k : ℂ) * z) - A_k k‖ = 0
            · rw [h0, zero_div, Real.log_zero]
            · exact Real.log_nonpos (div_nonneg (norm_nonneg _) (hr_m_01 m).1.le) ((div_le_one (hr_m_01 m).1).mpr hlt.le)), mul_zero]
        rw [hp0, zero_mul]
      · have hn0 : n_m m z = 0 := by dsimp [n_m, u_m]; rw [if_neg hmem, mul_zero]
        rw [hn0, mul_zero]
    -- Local C¹ functions `h₁, h₂` at `z₀ := b_m m / d k`!
    set z₀ : ℂ := b_m m / (d k : ℂ)
    have hP_z0_nz : (P k).eval (b_m m) - A_k k ≠ 0 := by
      rw [hP_bm]; have hsub : ((1 - r_m m : ℝ) : ℂ) * A_k k - A_k k = -((r_m m : ℂ) * A_k k) := by push_cast; ring
      rw [hsub]; exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hr_m_01 m).1.ne') (norm_ne_zero_iff.mp (by rw [(hsing k).1]; exact one_ne_zero)))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_nz⟩ : ∃ δ₁ > 0, ∀ z ∈ Metric.ball z₀ δ₁, (P k).eval ((d k : ℂ) * z) - A_k k ≠ 0 := by
      have hc : ContinuousAt (fun z : ℂ => (P k).eval ((d k : ℂ) * z) - A_k k) z₀ :=
        (P k).continuous.continuousAt.comp (continuous_const.mul continuous_id).continuousAt |>.sub continuousAt_const
      have hne : (P k).eval ((d k : ℂ) * z₀) - A_k k ≠ 0 := by
        rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by have := hd2 k; omega))]
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage ((P k).continuous.comp (continuous_const.mul continuous_id) |>.sub continuous_const)) z₀ hne
      exact ⟨r, hr, fun z hz => hb hz⟩
    set δ₀ : ℝ := min (min δ₁ (δ₂ / (d k : ℝ))) (3 * t / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ₁_pos (div_pos hδ₂_pos hd_pos)) (by positivity)
    -- `h₁ z := d_k⁻¹ * Real.log ‖((P k).eval (d_k z) - A_k) / r_m‖` (locally `Re(d_k⁻¹ * L₁ z)`)!
    obtain ⟨L₁, hL1_d, _, hL1_exp⟩ := exists_holomorphic_log_on_ball hδ₀_pos (mem_ball_self hδ₀_pos)
      (g := fun z => ((P k).eval ((d k : ℂ) * z) - A_k k) / (r_m m : ℂ))
      ((((P k).differentiable.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id) (mapsTo_univ _ _)).sub (differentiableOn_const _)).div_const _)
      (fun z hz => div_ne_zero (hδ₁_nz z (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)) (Complex.ofReal_ne_zero.mpr (hr_m_01 m).1.ne'))
      (Complex.exp_log (div_ne_zero (hδ₁_nz z₀ (mem_ball_self hδ₁_pos)) (Complex.ofReal_ne_zero.mpr (hr_m_01 m).1.ne')))
    let h₁ : ℂ → ℝ := fun z => ((((d k : ℝ)⁻¹ : ℝ) : ℂ) * L₁ z).re
    let h₂ : ℂ → ℝ := fun z => ((d k : ℝ)⁻¹) * h₂_raw ((d k : ℂ) * z)
    have hH1_d : DifferentiableOn ℂ (fun z => ((((d k : ℝ)⁻¹ : ℝ) : ℂ) * L₁ z)) (Metric.ball z₀ δ₀) :=
      (differentiableOn_const _).mul hL1_d
    have hh1_eq : ∀ z ∈ Metric.ball z₀ δ₀, h₁ z = ((d k : ℝ)⁻¹) * Real.log ‖((P k).eval ((d k : ℂ) * z) - A_k k) / (r_m m : ℂ)‖ := fun z hz => by
      dsimp [h₁]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have h1 := congrArg norm (hL1_exp z hz); rw [Complex.norm_exp] at h1; rw [← h1, Real.log_exp]
    have hh1_cd : ContDiffOn ℝ 1 h₁ (Metric.ball z₀ δ₀) :=
      ((re_holomorphic_grad_and_laplacian isOpen_ball hH1_d).1).of_le (by norm_num)
    have hh1_0 : h₁ z₀ = 0 := by
      rw [hh1_eq z₀ (mem_ball_self hδ₀_pos), show (d k : ℂ) * z₀ = b_m m from mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by have := hd2 k; omega)),
        hP_bm, show ((1 - r_m m : ℝ) : ℂ) * A_k k - A_k k = -((r_m m : ℂ) * A_k k) by push_cast; ring,
        norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_m_01 m).1.le, (hsing k).1, mul_one,
        div_self (hr_m_01 m).1.ne', Real.log_one, mul_zero]
    have hh1_grad : gradSqReal h₁ z₀ = (‖(P k).derivative.eval (b_m m)‖ / r_m m) ^ 2 := by
      rw [((re_holomorphic_grad_and_laplacian isOpen_ball hH1_d).2 z₀ (mem_ball_self hδ₀_pos)).2.2.1]
      -- Compute `deriv L₁ z₀ = (d k : ℂ) * P_k'(b_m) / (P_k(b_m) - A_k)`!
      have hL1_at := (hL1_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos))).hasDerivAt
      have hexp_d : HasDerivAt (fun z => Complex.exp (L₁ z)) (Complex.exp (L₁ z₀) * deriv L₁ z₀) z₀ := by
        simpa [mul_comm] using hL1_at.cexp
      have hg_d : HasDerivAt (fun z => ((P k).eval ((d k : ℂ) * z) - A_k k) / (r_m m : ℂ))
          ((P k).derivative.eval (b_m m) * (d k : ℂ) / (r_m m : ℂ)) z₀ := by
        have h1 := ((((P k).hasDerivAt ((d k : ℂ) * z₀)).comp z₀ (by simpa using (hasDerivAt_id z₀).const_mul (d k : ℂ))).sub_const (A_k k)).div_const (r_m m : ℂ)
        rwa [show (d k : ℂ) * z₀ = b_m m from mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by have := hd2 k; omega))] at h1
      have heq_d := (hexp_d.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos)) fun z hz => (hL1_exp z hz).symm)).unique hg_d
      rw [hL1_exp z₀ (mem_ball_self hδ₀_pos), show (d k : ℂ) * z₀ = b_m m from mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by have := hd2 k; omega))] at heq_d
      have h1 := congrArg norm heq_d
      rw [norm_mul, norm_div, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (hr_m_01 m).1.le,
        hP_bm, show ((1 - r_m m : ℝ) : ℂ) * A_k k - A_k k = -((r_m m : ℂ) * A_k k) by push_cast; ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_m_01 m).1.le, (hsing k).1, mul_one,
        div_self (hr_m_01 m).1.ne', one_mul] at h1
      have hder_c : deriv (fun z => ((((d k : ℝ)⁻¹ : ℝ) : ℂ) * L₁ z)) z₀ = (((d k : ℝ)⁻¹ : ℝ) : ℂ) * deriv L₁ z₀ :=
        (hL1_at.const_mul _).deriv
      rw [hder_c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), h1]
      congr 1; field_simp [hd_pos.ne', (hr_m_01 m).1.ne']
    have hdk_cne : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd2 k; omega)
    have hh2_cd : ContDiffOn ℝ 1 h₂ (Metric.ball z₀ δ₀) := by
      have hmaps : MapsTo (fun z : ℂ => (d k : ℂ) * z) (Metric.ball z₀ δ₀) (Metric.ball (b_m m) δ₂) := fun z hz => by
        rw [mem_ball, dist_eq_norm] at hz ⊢
        have hsub : (d k : ℂ) * z - b_m m = (d k : ℂ) * (z - z₀) := by dsimp [z₀]; field_simp [hdk_cne]
        rw [hsub, norm_mul, Complex.norm_natCast]
        have hlt : ‖z - z₀‖ < δ₂ / (d k : ℝ) := lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _))
        exact (lt_div_iff₀' hd_pos).mp hlt
      exact contDiffOn_const.mul ((hh₂_cd.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id).contDiffOn hmaps)
    have hh2_0 : h₂ z₀ = 0 := by
      dsimp [h₂]; rw [show (d k : ℂ) * z₀ = b_m m from mul_div_cancel₀ _ hdk_cne, hh₂_0, mul_zero]
    have hh2_grad : gradSqReal h₂ z₀ = ((((K_m m).map (fun c => 2 * (ξ_m m c).re)).sum) * (‖(P k).derivative.eval (b_m m)‖ / r_m m)) ^ 2 := by
      have hmaps : (d k : ℂ) * z₀ = b_m m := mul_div_cancel₀ _ hdk_cne
      have hd_raw : DifferentiableAt ℝ h₂_raw (b_m m) := (hh₂_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ₂_pos))
      let L : ℂ →L[ℝ] ℂ := (d k : ℝ) • ContinuousLinearMap.id ℝ ℂ
      have hL : HasFDerivAt (fun u : ℂ => (d k : ℂ) * u) L z₀ :=
        (L.hasFDerivAt (x := z₀)).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [L, Complex.real_smul])
      have hcomp := ((hmaps ▸ hd_raw).hasFDerivAt.comp z₀ hL).const_mul ((d k : ℝ)⁻¹)
      have hpx : partialX h₂ z₀ = partialX h₂_raw (b_m m) := by
        simpa [partialX, h₂, Function.comp_def, L, map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', hmaps] using
          congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) hcomp.fderiv
      have hpy : partialY h₂ z₀ = partialY h₂_raw (b_m m) := by
        simpa [partialY, h₂, Function.comp_def, L, map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', hmaps] using
          congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) hcomp.fderiv
      unfold gradSqReal; rw [hpx, hpy]; exact hgrad_h2
    have hloc1 : ∀ z ∈ Metric.ball z₀ δ₀, p_m m z = max (h₁ z) 0 := fun z hz => by
      rw [hh1_eq z hz]; dsimp [p_m, logPos]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr_m_01 m).1.le, mul_max_of_nonneg _ _ (inv_nonneg.mpr hd_pos.le), mul_zero, max_comm]
    have hloc2 : ∀ z ∈ Metric.ball z₀ δ₀, n_m m z = max (h₂ z) 0 := fun z hz => by
      have hz' : ‖z - z₀‖ < δ₀ := by simpa [mem_ball, dist_eq_norm] using hz
      have hdz : (d k : ℂ) * z ∈ Metric.ball (b_m m) δ₂ := by
        rw [mem_ball, dist_eq_norm]
        have hsub : (d k : ℂ) * z - b_m m = (d k : ℂ) * (z - z₀) := by dsimp [z₀]; field_simp [hdk_cne]
        rw [hsub, norm_mul, Complex.norm_natCast]
        exact (lt_div_iff₀' hd_pos).mp (lt_of_lt_of_le hz' ((min_le_left _ _).trans (min_le_right _ _)))
      have hmax := hh₂_max ((d k : ℂ) * z) hdz
      dsimp only at hmax
      change ((d k : ℝ)⁻¹) * u_m m ((d k : ℂ) * z) = max (((d k : ℝ)⁻¹) * h₂_raw ((d k : ℂ) * z)) 0
      dsimp only [u_m, U_m]
      exact (congrArg (fun r => ((d k : ℝ)⁻¹) * r) hmax).trans (by rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hd_pos.le), mul_zero])
    -- Apply `lemma_4_1_c_acf_monotone_and_lower` + `lemma_4_1_c_disc_avg_lower`!
    have hg1_pos : 0 < gradSqReal h₁ z₀ := by rw [hh1_grad]; exact sq_pos_of_pos (by linarith [min_le_right (ε / (4 * (t ^ 2 + 1))) (1 / 4)])
    have hg2_pos : 0 < gradSqReal h₂ z₀ := by rw [hh2_grad]; exact sq_pos_of_pos (by linarith [min_le_right (ε / (4 * (t ^ 2 + 1))) (1 / 4)])
    have hacf := lemma_4_1_c_acf_monotone_and_lower hp_phase hn_phase hdisj hδ₀_pos (min_le_right _ _)
      hh1_cd hh2_cd hh1_0 hh2_0 hg1_pos hg2_pos hloc1 hloc2
    have hdisc := lemma_4_1_c_disc_avg_lower hp_phase hn_phase ht0 (by linarith : t < 3 * t / 2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hacf.2.2.2.1
    rw [discAvgSq_eq_ball_avg hp_phase ht0 (by linarith), discAvgSq_eq_ball_avg hn_phase ht0 (by linarith)] at hdisc
    -- Lower bound on LHS of `hdisc`: `t² / 4 - ε / 2 ≤ √(gradSq h₁) * √(gradSq h₂) * t² / 4`!
    have hlhs_ge : t ^ 2 / 4 - ε / 2 ≤ Real.sqrt (gradSqReal h₁ z₀) * Real.sqrt (gradSqReal h₂ z₀) * t ^ 2 / 4 := by
      have hg1_ge : 1 - η_s ≤ Real.sqrt (gradSqReal h₁ z₀) := by
        rw [hh1_grad, Real.sqrt_sq (div_nonneg (norm_nonneg _) (hr_m_01 m).1.le)]; exact ha.le
      have hg2_ge : 1 - η_s ≤ Real.sqrt (gradSqReal h₂ z₀) := by
        rw [hh2_grad, Real.sqrt_sq (by linarith [min_le_right (ε / (4 * (t ^ 2 + 1))) (1 / 4)])]; exact hκ
      have hprod : (1 - η_s) * (1 - η_s) ≤ Real.sqrt (gradSqReal h₁ z₀) * Real.sqrt (gradSqReal h₂ z₀) :=
        mul_le_mul hg1_ge hg2_ge (by linarith [min_le_right (ε / (4 * (t ^ 2 + 1))) (1 / 4)]) (Real.sqrt_nonneg _)
      have h1 : 1 - 2 * η_s ≤ (1 - η_s) * (1 - η_s) := by nlinarith [sq_nonneg η_s]
      have h2 : η_s * t ^ 2 ≤ ε / 4 := by
        have := (le_div_iff₀ (by positivity : 0 < 4 * (t ^ 2 + 1))).mp (min_le_left (ε / (4 * (t ^ 2 + 1))) (1 / 4))
        nlinarith [sq_nonneg t]
      nlinarith
    -- Upper bound 1 on `p_m m`: `(π t²)⁻¹ ∫_{ball z₀ t} (p_m m z)² ≤ (π t²)⁻¹ ∫_{ball 0 t} (max 0 (H z))² + ε / 4`!
    have hp_up : (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball z₀ t, (p_m m z) ^ 2 ≤
        ((Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) t, (max 0 (H z)) ^ 2) + ε / 4 := by
      have hsub_rs : Metric.ball z₀ t ⊆ Metric.ball (0 : ℂ) (t + r_s) := fun z hz => by
        rw [mem_ball_zero_iff]
        have h1 : ‖z - z₀‖ < t := by simpa [mem_ball, dist_eq_norm] using hz
        have h2 : ‖z₀‖ < r_s := lt_of_lt_of_le hbd_s (min_le_left _ _)
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ < t + r_s := by linarith
      have hsub_t' : Metric.ball z₀ t ⊆ Metric.closedBall (0 : ℂ) t' :=
        hsub_rs.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      have hpt_sq : ∀ z ∈ Metric.ball z₀ t, (p_m m z) ^ 2 ≤ (max 0 (H z)) ^ 2 + ε / 8 := fun z hz => by
        have h1 := hp_close z (hsub_t' hz)
        have hd1 : |p_m m z - max 0 (H z)| < 1 := by rw [abs_sub_comm]; exact lt_of_lt_of_le h1 (min_le_left _ _)
        have hd2' : |p_m m z - max 0 (H z)| < ε / (32 * M_p) := by rw [abs_sub_comm]; exact lt_of_lt_of_le h1 (min_le_right _ _)
        have hmax_le : max 0 (H z) ≤ M_p := (hzH (hsub_t' hz)).trans (le_max_left _ _)
        have hp_le : p_m m z ≤ M_p + 1 := by linarith [(abs_lt.mp hd1).2]
        have hsq_diff : (p_m m z) ^ 2 - (max 0 (H z)) ^ 2 = (p_m m z - max 0 (H z)) * (p_m m z + max 0 (H z)) := by ring
        have hle_sum : p_m m z + max 0 (H z) ≤ 3 * M_p := by linarith [le_max_right (max 0 (H zH)) 1]
        have hprod : |p_m m z - max 0 (H z)| * (3 * M_p) < ε / 8 := by
          have := (lt_div_iff₀ (by positivity : 0 < 32 * M_p)).mp hd2'; linarith
        have hnn_sum : 0 ≤ p_m m z + max 0 (H z) := add_nonneg (hp_phase.nonneg z (Metric.ball_subset_ball (by linarith) hz)) (le_max_left _ _)
        have hbound : (p_m m z - max 0 (H z)) * (p_m m z + max 0 (H z)) ≤ |p_m m z - max 0 (H z)| * (3 * M_p) := by
          calc _ ≤ |p_m m z - max 0 (H z)| * (p_m m z + max 0 (H z)) := mul_le_mul_of_nonneg_right (le_abs_self _) hnn_sum
            _ ≤ |p_m m z - max 0 (H z)| * (3 * M_p) := mul_le_mul_of_nonneg_left hle_sum (abs_nonneg _)
        linarith
      have hint_p : IntegrableOn (fun z => (p_m m z) ^ 2) (Metric.ball z₀ t) volume :=
        ((hp_phase.continuousOn.mono (closedBall_subset_ball (by linarith : t < 3 * t / 2))).pow 2).integrableOn_compact
          (isCompact_closedBall z₀ t) |>.mono_set ball_subset_closedBall
      have hint_H : IntegrableOn (fun z => (max 0 (H z)) ^ 2) (Metric.ball (0 : ℂ) (t + r_s)) volume :=
        (hmax_H_cont.pow 2).mono (closedBall_subset_closedBall (by linarith)) |>.integrableOn_compact
          (isCompact_closedBall 0 (t + r_s)) |>.mono_set ball_subset_closedBall
      have hint_c : IntegrableOn (fun _ : ℂ => ε / 8) (Metric.ball z₀ t) volume :=
        integrableOn_const (by rw [Complex.volume_ball]; exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne)
      have hmono := setIntegral_mono_on hint_p ((hint_H.mono_set hsub_rs).add hint_c) isOpen_ball.measurableSet hpt_sq
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (hint_H.mono_set hsub_rs) hint_c, setIntegral_const, smul_eq_mul] at hmono
      have hvol : volume.real (Metric.ball z₀ t) = Real.pi * t ^ 2 := by
        rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
      rw [hvol] at hmono
      have hmono2 : (∫ z in Metric.ball z₀ t, (max 0 (H z)) ^ 2) ≤
          (∫ z in Metric.ball (0 : ℂ) t, (max 0 (H z)) ^ 2) + Real.pi * ((t + r_s) ^ 2 - t ^ 2) * M_p ^ 2 := by
        have h1 := setIntegral_mono_set hint_H (Eventually.of_forall fun _ => sq_nonneg _) hsub_rs.eventuallyLE
        have hunion : Metric.ball (0 : ℂ) t ∪ (Metric.ball (0 : ℂ) (t + r_s) \ Metric.ball (0 : ℂ) t) = Metric.ball (0 : ℂ) (t + r_s) :=
          Set.union_diff_cancel (Metric.ball_subset_ball (by linarith))
        have hsp : (∫ z in Metric.ball (0 : ℂ) (t + r_s), (max 0 (H z)) ^ 2) =
            (∫ z in Metric.ball (0 : ℂ) t, (max 0 (H z)) ^ 2) +
            (∫ z in Metric.ball (0 : ℂ) (t + r_s) \ Metric.ball (0 : ℂ) t, (max 0 (H z)) ^ 2) := by
          conv_lhs => rw [← hunion]
          exact setIntegral_union disjoint_sdiff_self_right (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
            (hint_H.mono_set (Metric.ball_subset_ball (by linarith))) (hint_H.mono_set diff_subset)
        have hdiff_le : (∫ z in Metric.ball (0 : ℂ) (t + r_s) \ Metric.ball (0 : ℂ) t, (max 0 (H z)) ^ 2) ≤
            Real.pi * ((t + r_s) ^ 2 - t ^ 2) * M_p ^ 2 := by
          have hc_i : IntegrableOn (fun _ : ℂ => M_p ^ 2) (Metric.ball (0 : ℂ) (t + r_s) \ Metric.ball (0 : ℂ) t) volume :=
            integrableOn_const ((measure_mono diff_subset).trans_lt (by rw [Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)).ne
          have h2 := setIntegral_mono_on (hint_H.mono_set diff_subset) hc_i (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
            (fun z hz => pow_le_pow_left₀ (le_max_left _ _) ((hzH (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz.1))).trans (le_max_left _ _)) 2)
          rw [setIntegral_const, smul_eq_mul] at h2
          have hvd : volume.real (Metric.ball (0 : ℂ) (t + r_s) \ Metric.ball (0 : ℂ) t) = Real.pi * ((t + r_s) ^ 2 - t ^ 2) := by
            rw [Measure.real, measure_diff (Metric.ball_subset_ball (by linarith)) isOpen_ball.nullMeasurableSet
              (by rw [Complex.volume_ball]; exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne),
              ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball (by linarith)))
                (by rw [Complex.volume_ball]; exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne),
              Complex.volume_ball, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith), ENNReal.coe_toReal, NNReal.coe_real_pi,
              ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
          rw [hvd] at h2; exact h2
        exact h1.trans (hsp.le.trans (add_le_add le_rfl hdiff_le))
      have hmul := mul_le_mul_of_nonneg_left (hmono.trans (add_le_add hmono2 le_rfl)) (inv_nonneg.mpr (by positivity : 0 ≤ Real.pi * t ^ 2))
      have hrew : (Real.pi * t ^ 2)⁻¹ * ((∫ z in Metric.ball (0 : ℂ) t, (max 0 (H z)) ^ 2) +
          Real.pi * ((t + r_s) ^ 2 - t ^ 2) * M_p ^ 2 + Real.pi * t ^ 2 * (ε / 8)) =
          (Real.pi * t ^ 2)⁻¹ * (∫ z in Metric.ball (0 : ℂ) t, (max 0 (H z)) ^ 2) +
          M_p ^ 2 * ((t + r_s) ^ 2 - t ^ 2) / t ^ 2 + ε / 8 := by field_simp [Real.pi_pos.ne', ht0.ne']
      rw [hrew] at hmul; linarith
    -- Upper bound 2 on `n_m m`: via `prop_3_2_continuum_markov` + `greenSum_le_log_markov_div_deriv` + `hL2_m`!
    have hn_up : (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball z₀ t, (n_m m z) ^ 2 ≤
        ((Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) t, (max 0 (-H z)) ^ 2) + ε / 4 := by
      -- Continuum Markov on `closure (U_m m)`: `K_m m` is nonempty (since `κ_m ≥ 1 - η_s > 0`), so `diam(closure U_m) ≥ d_k / 4`, giving `‖P_k'‖ ≤ C_M * d_k` on `U_m`!
      have hKm_ne : K_m m ≠ 0 := by
        intro h0; rw [h0] at hκ; simp at hκ; linarith [min_le_right (ε / (4 * (t ^ 2 + 1))) (1 / 4)]
      obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hKm_ne
      have hc₀_U : c₀ ∈ U_m m := hVm_sub (Multiset.mem_filter.mp hc₀).2
      have hUm_bdd : Bornology.IsBounded (U_m m) := by
        have hpre : U_m m ⊆ {z : ℂ | ‖(P k).eval z‖ ≤ 2} := fun z hz => by
          have h1 : ‖(P k).eval z - A_k k‖ < r_m m := by simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset ((P k).eval ⁻¹' Metric.ball (A_k k) (r_m m)) _ hz
          calc ‖(P k).eval z‖ = ‖((P k).eval z - A_k k) + A_k k‖ := by ring_nf
            _ ≤ ‖(P k).eval z - A_k k‖ + ‖A_k k‖ := norm_add_le _ _
            _ ≤ 2 := by rw [(hsing k).1]; linarith [(hr_m_01 m).2]
        obtain ⟨M_b, _, hMb⟩ := s2_poly_bounded_preimage (hd2 k) (hnorm k).1 2
        exact (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨M_b, fun z hz => mem_closedBall_zero_iff.mpr (hMb z (hpre hz))⟩
      have hcl_comp : IsCompact (closure (U_m m)) := hUm_bdd.isCompact_closure
      have hcl_conn : IsConnected (closure (U_m m)) := hUm_nh.2.1.closure
      have hdiam_ge : (d k : ℝ) / 4 ≤ Metric.diam (closure (U_m m)) := by
        have h1 : dist c₀ (b_m m) ≤ Metric.diam (closure (U_m m)) :=
          Metric.dist_le_diam_of_mem hUm_bdd.closure (subset_closure hc₀_U) hbm_fr.1
        rw [dist_eq_norm] at h1
        have htri := norm_sub_norm_le c₀ (b_m m)
        linarith [hc_far c₀ hc₀]
      have hmarkov : ∀ z ∈ U_m m, ‖(P k).derivative.eval z‖ ≤ C_M * (d k : ℝ) := by
        intro z hz
        let Q := P k - C (A_k k)
        have hQ_deg : Q.natDegree ≤ d k := le_trans (Polynomial.natDegree_sub_le _ _) (by simp [(hnorm k).1])
        have hQ_der : Q.derivative.eval z = (P k).derivative.eval z := by dsimp [Q]; simp
        have hcm := prop_3_2_continuum_markov (d k) (by have := hd2 k; omega) Q hQ_deg (closure (U_m m))
          hcl_comp hcl_conn (by linarith) z (subset_closure hz)
        rw [hQ_der] at hcm
        have hsup_le : sSup ((fun w : ℂ => ‖Q.eval w‖) '' closure (U_m m)) ≤ 1 := by
          refine csSup_le (hcl_conn.nonempty.image _) ?_
          rintro _ ⟨w, hw, rfl⟩
          have h1 : ‖(P k).eval w - A_k k‖ ≤ r_m m := by
            have hcl := closure_mono (Set.image_subset_iff.mpr (connectedComponentIn_subset ((P k).eval ⁻¹' Metric.ball (A_k k) (r_m m)) (p₀_m m)))
              (image_closure_subset_closure_image (P k).continuous ⟨w, hw, rfl⟩)
            simpa [mem_closedBall, dist_eq_norm] using closure_ball_subset_closedBall hcl
          simpa [Q] using h1.trans (hr_m_01 m).2.le
        have h1 : (2 * Real.cosh 2 * (d k : ℝ) ^ 2 / Metric.diam (closure (U_m m))) ≤ 8 * Real.cosh 2 * (d k : ℝ) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [mul_pos (Real.cosh_pos 2) hd_pos]
        have h2 := hcm.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
        rw [mul_one] at h2; dsimp [C_M]; nlinarith [Real.cosh_pos 2]
      -- Pointwise bound `(n_m m z) ^ 2 ≤ (max 0 (d_k⁻¹ log(C_M d_k) - d_k⁻¹ log ‖P_k'(d_k z)‖)) ^ 2` a.e. on `ball z₀ t`!
      have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
      have hfin : {z : ℂ | (P k).derivative.eval ((d k : ℂ) * z) = 0}.Finite := by
        have hsub : {z : ℂ | (P k).derivative.eval ((d k : ℂ) * z) = 0} ⊆ (fun c : ℂ => c / (d k : ℂ)) '' (criticalPoints (P k)) :=
          fun z hz => ⟨(d k : ℂ) * z, hz, by dsimp only; rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by have := hd2 k; omega))]⟩
        exact ((dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).1.image _).subset hsub
      have hae_nz : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ t)), (P k).derivative.eval ((d k : ℂ) * z) ≠ 0 := by
        rw [ae_restrict_iff' isOpen_ball.measurableSet]
        have h1 : ∀ᵐ z ∂volume, z ∉ {w : ℂ | (P k).derivative.eval ((d k : ℂ) * w) = 0} := by rw [ae_iff]; simpa using hfin.measure_zero volume
        exact h1.mono fun z hz _ => hz
      have hpt_ae : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ t)), (n_m m z) ^ 2 ≤
          (max 0 (((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ)) - ((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖)) ^ 2 := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hae_nz] with z hz hnz
        have hnn : 0 ≤ n_m m z := hn_phase.nonneg z (Metric.ball_subset_ball (by linarith) hz)
        refine pow_le_pow_left₀ hnn ?_ 2
        by_cases hdz : (d k : ℂ) * z ∈ U_m m
        · have hKm_le : K_m m ≤ (criticalCopies (P k)).filter (fun c => c ∈ U_m m) :=
            Multiset.le_iff_count.mpr fun c => by
              by_cases hc : c ∈ V_m m
              · simp [K_m, k, Multiset.count_filter, hc, hVm_sub hc]
              · simp [K_m, k, Multiset.count_filter, hc]
          have hle_u := greenSum_le_log_markov_div_deriv (hd2 k) (hnorm k) (hr_m_01 m).1 (by positivity) hp₀_ball hmarkov
            hξm_d hξm_b (K_m m) hKm_le hdz hnz
          have h1 : n_m m z ≤ ((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ)) - ((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖ := by
            dsimp [n_m, u_m]; rw [if_pos hdz, ← mul_sub]; exact mul_le_mul_of_nonneg_left hle_u (inv_nonneg.mpr hd_pos.le)
          exact h1.trans (le_max_right _ _)
        · have h0 : n_m m z = 0 := by dsimp [n_m, u_m]; rw [if_neg hdz, mul_zero]
          rw [h0]; exact le_max_left _ _
      have hint_n : IntegrableOn (fun z => (n_m m z) ^ 2) (Metric.ball z₀ t) volume :=
        ((hn_phase.continuousOn.mono (closedBall_subset_ball (by linarith : t < 3 * t / 2))).pow 2).integrableOn_compact
          (isCompact_closedBall z₀ t) |>.mono_set ball_subset_closedBall
      -- Integrability of RHS follows because `hL2_m` bounds it? Wait: verify RHS is integrable (`g_k` is bounded by `C + |log ‖P_k'‖|` which is `L²` by `integral_ball_log_sub_sq_le` — or simply split via `P_k'(d_k z) = ∏ (1 - z / u_j)`!):
      -- Actually `hint_n` is ALREADY integrable and `0 ≤ n_m m z ≤ max 0 (...)`! We need `IntegrableOn (fun z => (max 0 (...)) ^ 2) (ball z₀ t) volume`!
      -- Every `(max 0 (a - d_k⁻¹ ∑_c log ‖d_k z - c‖))² ≤ 2 a² + 2 d_k⁻² * n * ∑_c (log ‖d_k z - c‖)²`, and each `(log ‖z - u‖)²` is integrable on any ball!
      have hint_rhs : IntegrableOn (fun z => (max 0 (((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ)) -
          ((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖)) ^ 2) (Metric.ball z₀ t) volume := by
        -- Use `IntegrableOn (fun z => (Real.log ‖z - u‖) ^ 2) (ball z₀ t)` for every `u ∈ ℂ` (on `ball u R_u ⊇ ball z₀ t` by scaling `integral_ball_one_log_norm_sq`)!
        have hlog_int_any : ∀ u : ℂ, IntegrableOn (fun z : ℂ => (Real.log ‖z - u‖) ^ 2) (Metric.ball z₀ t) volume := fun u => by
          set R_u : ℝ := ‖z₀ - u‖ + t + 1
          have hRu_pos : 0 < R_u := by dsimp [R_u]; positivity
          have hsub : Metric.ball z₀ t ⊆ Metric.ball u R_u := fun z hz => by
            rw [mem_ball, dist_eq_norm] at hz ⊢
            calc ‖z - u‖ = ‖(z - z₀) + (z₀ - u)‖ := by ring_nf
              _ ≤ ‖z - z₀‖ + ‖z₀ - u‖ := norm_add_le _ _
              _ < R_u := by dsimp [R_u]; linarith
          have hint1 : IntegrableOn (fun w : ℂ => (Real.log ‖w‖) ^ 2) (Metric.ball (0 : ℂ) 1) volume := by
            by_contra hnot; have h0 := integral_undef hnot; rw [integral_ball_one_log_norm_sq] at h0; linarith [Real.pi_pos]
          have hint_Ru : IntegrableOn (fun w : ℂ => (Real.log ‖w‖) ^ 2) (Metric.ball (0 : ℂ) R_u) volume := by
            have h1_ind : Integrable ((Metric.ball (0 : ℂ) 1).indicator (fun w : ℂ => (Real.log ‖w‖) ^ 2)) volume :=
              (integrable_indicator_iff isOpen_ball.measurableSet).mpr hint1
            have hdom_Ru : IntegrableOn (fun w : ℂ => (Metric.ball (0 : ℂ) 1).indicator (fun x : ℂ => (Real.log ‖x‖) ^ 2) w + (Real.log R_u) ^ 2)
                (Metric.ball (0 : ℂ) R_u) volume :=
              h1_ind.integrableOn.add (integrableOn_const
                (by rw [Complex.volume_ball]; exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne))
            refine hdom_Ru.mono' ((Real.measurable_log.comp continuous_norm.measurable).pow_const 2).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            by_cases hw1 : w ∈ Metric.ball (0 : ℂ) 1
            · rw [Set.indicator_of_mem hw1]; linarith [sq_nonneg (Real.log R_u)]
            · rw [Set.indicator_of_notMem hw1, zero_add]
              have hge1 : 1 ≤ ‖w‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hw1)
              have hltR : ‖w‖ < R_u := mem_ball_zero_iff.mp hw
              exact pow_le_pow_left₀ (Real.log_nonneg hge1) (Real.log_le_log (by linarith) hltR.le) 2
          have hind_Ru : ∀ z : ℂ, (Metric.ball (0 : ℂ) R_u).indicator (fun w : ℂ => (Real.log ‖w‖) ^ 2) (z - u) =
              (Metric.ball u R_u).indicator (fun w : ℂ => (Real.log ‖w - u‖) ^ 2) z := fun z => by
            by_cases hz : z ∈ Metric.ball u R_u
            · have hz' : z - u ∈ Metric.ball (0 : ℂ) R_u := by simpa [mem_ball, dist_eq_norm] using hz
              simp [hz, hz']
            · have hz' : z - u ∉ Metric.ball (0 : ℂ) R_u := by simpa [mem_ball, dist_eq_norm] using hz
              simp [hz, hz']
          have hshift : IntegrableOn (fun z : ℂ => (Real.log ‖z - u‖) ^ 2) (Metric.ball u R_u) volume :=
            (integrable_indicator_iff isOpen_ball.measurableSet).mp
              ((((integrable_indicator_iff isOpen_ball.measurableSet).mpr hint_Ru).comp_sub_right u).congr (Eventually.of_forall hind_Ru))
          exact hshift.mono_set hsub
        -- Bound `log ‖(P k)'(d_k z)‖ = log ‖lc‖ + ∑_c log ‖d_k z - c‖`!
        have hlc_ne : (P k).derivative.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP'_ne
        set A_c : ℝ := |((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ))| + |((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.leadingCoeff‖| +
            |Real.log (d k : ℝ)|
        have hsum_int : ∀ M : Multiset ℂ, IntegrableOn (fun z : ℂ => (M.map (fun c => (Real.log ‖z - c / (d k : ℂ)‖) ^ 2)).sum) (Metric.ball z₀ t) volume := fun M => by
          induction M using Multiset.induction_on with
          | empty => simp [integrableOn_zero]
          | cons c s ih =>
            exact ((hlog_int_any (c / (d k : ℂ))).add ih).congr_fun
              (fun z _ => by simp only [Pi.add_apply, Multiset.map_cons, Multiset.sum_cons]) isOpen_ball.measurableSet
        have hdom_int : IntegrableOn (fun z : ℂ => 2 * A_c ^ 2 + 2 * ((criticalCopies (P k)).card : ℝ) *
            ((criticalCopies (P k)).map (fun c => (Real.log ‖z - c / (d k : ℂ)‖) ^ 2)).sum) (Metric.ball z₀ t) volume :=
          (integrableOn_const (by rw [Complex.volume_ball]; exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne)).add
            ((hsum_int _).const_mul _)
        have hm_rhs : AEStronglyMeasurable (fun z => (max 0 (((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ)) -
            ((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖)) ^ 2) (volume.restrict (Metric.ball z₀ t)) :=
          ((measurable_const.max (measurable_const.sub (measurable_const.mul (Real.measurable_log.comp
            (continuous_norm.measurable.comp ((P k).derivative.continuous.measurable.comp (measurable_const.mul measurable_id))))))).pow_const 2).aestronglyMeasurable
        refine hdom_int.mono' hm_rhs ?_
        filter_upwards [hae_nz] with z hnz
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hpeq := congrArg (fun q : ℂ[X] => q.eval ((d k : ℂ) * z)) (IsAlgClosed.splits (P k).derivative).eq_prod_roots
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
          Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X] at hpeq
        have hlog_eq : Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖ =
            Real.log ‖(P k).derivative.leadingCoeff‖ + ((criticalCopies (P k)).card : ℝ) * Real.log (d k : ℝ) +
            ((criticalCopies (P k)).map (fun c => Real.log ‖z - c / (d k : ℂ)‖)).sum := by
          rw [hpeq, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hlc_ne) (norm_ne_zero_iff.mpr fun h0 => by rw [h0, mul_zero] at hpeq; exact hnz hpeq)]
          have hind : ∀ M : Multiset ℂ, (∀ c ∈ M, (d k : ℂ) * z - c ≠ 0) →
              Real.log ‖(M.map (fun c => (d k : ℂ) * z - c)).prod‖ =
              (M.card : ℝ) * Real.log (d k : ℝ) + (M.map (fun c => Real.log ‖z - c / (d k : ℂ)‖)).sum := fun M hM => by
            induction M using Multiset.induction_on with
            | empty => simp
            | cons c s ih =>
              have h1 := hM c (Multiset.mem_cons_self c s)
              have h2 : (s.map (fun x => (d k : ℂ) * z - x)).prod ≠ 0 := fun h0 => by
                rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨x, hx, hx0⟩; exact hM x (Multiset.mem_cons_of_mem hx) hx0
              have hd_cne : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd2 k; omega)
              have hfac : (d k : ℂ) * z - c = (d k : ℂ) * (z - c / (d k : ℂ)) := by field_simp [hd_cne]
              have hzu_nz : z - c / (d k : ℂ) ≠ 0 := fun h0 => h1 (by rw [hfac, h0, mul_zero])
              rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
                norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2), ih (fun c' hc' => hM c' (Multiset.mem_cons_of_mem hc')),
                hfac, norm_mul, Complex.norm_natCast, Real.log_mul hd_pos.ne' (norm_ne_zero_iff.mpr hzu_nz)]; ring
          dsimp [criticalCopies]
          rw [hind _ fun c hc h0 => by
            have : (0 : ℂ) ∈ ((P k).derivative.roots.map (fun x => (d k : ℂ) * z - x)) := Multiset.mem_map.mpr ⟨c, hc, h0⟩
            rw [Multiset.prod_eq_zero this, mul_zero] at hpeq; exact hnz hpeq]; ring
        have hcard_le : ((criticalCopies (P k)).card : ℝ) ≤ (d k : ℝ) := by
          have hdeg' : (P k).derivative.natDegree = d k - 1 := by exact natDegree_derivative_eq_sub_one (hd2 k) (hnorm k).1
          have hc : (criticalCopies (P k)).card = d k - 1 := by dsimp [criticalCopies]; rw [(IsAlgClosed.splits (P k).derivative).natDegree_eq_card_roots.symm, hdeg']
          rw [hc]; exact_mod_cast Nat.sub_le (d k) 1
        have hcs : ((criticalCopies (P k)).map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum ^ 2 ≤
            ((criticalCopies (P k)).card : ℝ) * ((criticalCopies (P k)).map (fun c => (Real.log ‖z - c / (d k : ℂ)‖) ^ 2)).sum := by
          have hcs_m : ∀ M : Multiset ℂ, (M.map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum ^ 2 ≤
              (M.card : ℝ) * (M.map (fun c => (Real.log ‖z - c / (d k : ℂ)‖) ^ 2)).sum := fun M => by
            induction M using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
              have hsq : ∀ (S : Multiset ℂ), 2 * |Real.log ‖z - a / (d k : ℂ)‖| * (S.map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum ≤
                  (S.card : ℝ) * (Real.log ‖z - a / (d k : ℂ)‖) ^ 2 + (S.map (fun c => (Real.log ‖z - c / (d k : ℂ)‖) ^ 2)).sum := fun S => by
                induction S using Multiset.induction_on with
                | empty => simp
                | cons b t ih2 =>
                  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
                  nlinarith [sq_nonneg (|Real.log ‖z - a / (d k : ℂ)‖| - |Real.log ‖z - b / (d k : ℂ)‖|),
                    sq_abs (Real.log ‖z - a / (d k : ℂ)‖), sq_abs (Real.log ‖z - b / (d k : ℂ)‖)]
              have ha2 : |Real.log ‖z - a / (d k : ℂ)‖| ^ 2 = (Real.log ‖z - a / (d k : ℂ)‖) ^ 2 := sq_abs _
              nlinarith [hsq s]
          exact hcs_m _
        have habs_s : |((criticalCopies (P k)).map (fun c => Real.log ‖z - c / (d k : ℂ)‖)).sum| ≤
            ((criticalCopies (P k)).map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum := by
          have hi : ∀ M : Multiset ℂ, |(M.map (fun c => Real.log ‖z - c / (d k : ℂ)‖)).sum| ≤ (M.map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum := fun M => by
            induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (abs_add_le _ _).trans (by linarith)
          exact hi _
        have hnn_abs_sum : 0 ≤ ((criticalCopies (P k)).map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum :=
          Multiset.sum_nonneg fun y hy => by rcases Multiset.mem_map.mp hy with ⟨_, _, rfl⟩; exact abs_nonneg _
        have hval_le : max 0 (((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ)) - ((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval ((d k : ℂ) * z)‖) ≤
            A_c + ((criticalCopies (P k)).map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum := by
          refine max_le (add_nonneg (by dsimp [A_c]; positivity) hnn_abs_sum) ?_
          rw [hlog_eq]
          have h1 : -(((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.leadingCoeff‖) ≤ |((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.leadingCoeff‖| := neg_le_abs _
          have h2 : -(((d k : ℝ)⁻¹) * (((criticalCopies (P k)).card : ℝ) * Real.log (d k : ℝ))) ≤ |Real.log (d k : ℝ)| := by
            have hnn : 0 ≤ ((d k : ℝ)⁻¹) * ((criticalCopies (P k)).card : ℝ) := by positivity
            have hle1 : ((d k : ℝ)⁻¹) * ((criticalCopies (P k)).card : ℝ) ≤ 1 := by rw [inv_mul_le_iff₀ hd_pos]; linarith
            have hlg : 0 ≤ Real.log (d k : ℝ) := Real.log_nonneg (by linarith)
            have hprod_nn : 0 ≤ ((d k : ℝ)⁻¹) * (((criticalCopies (P k)).card : ℝ) * Real.log (d k : ℝ)) := by
              rw [← mul_assoc]; exact mul_nonneg hnn hlg
            linarith [abs_nonneg (Real.log (d k : ℝ))]
          have h3 : -(((d k : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => Real.log ‖z - c / (d k : ℂ)‖)).sum) ≤
              ((criticalCopies (P k)).map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum := by
            have hinv1 : (d k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            have hneg := mul_le_mul_of_nonneg_left (neg_le_abs ((criticalCopies (P k)).map (fun c => Real.log ‖z - c / (d k : ℂ)‖)).sum) (inv_nonneg.mpr hd_pos.le)
            rw [mul_neg] at hneg
            exact hneg.trans ((mul_le_mul hinv1 habs_s (abs_nonneg _) zero_le_one).trans (one_mul _).le)
          have h4 : ((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ)) ≤ |((d k : ℝ)⁻¹) * Real.log (C_M * (d k : ℝ))| := le_abs_self _
          have hdist : ((d k : ℝ)⁻¹) * (Real.log ‖(P k).derivative.leadingCoeff‖ + ((criticalCopies (P k)).card : ℝ) * Real.log (d k : ℝ) +
              ((criticalCopies (P k)).map (fun c => Real.log ‖z - c / (d k : ℂ)‖)).sum) =
              ((d k : ℝ)⁻¹) * Real.log ‖(P k).derivative.leadingCoeff‖ +
              ((d k : ℝ)⁻¹) * (((criticalCopies (P k)).card : ℝ) * Real.log (d k : ℝ)) +
              ((d k : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => Real.log ‖z - c / (d k : ℂ)‖)).sum := by ring
          rw [hdist]; dsimp [A_c]; linarith
        have hsq := pow_le_pow_left₀ (le_max_left _ _) hval_le 2
        have h2ab : (A_c + ((criticalCopies (P k)).map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum) ^ 2 ≤
            2 * A_c ^ 2 + 2 * ((criticalCopies (P k)).map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum ^ 2 := by
          nlinarith [sq_nonneg (A_c - ((criticalCopies (P k)).map (fun c => |Real.log ‖z - c / (d k : ℂ)‖|)).sum)]
        linarith
      have hmono := integral_mono_ae hint_n hint_rhs hpt_ae
      have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (by positivity : 0 ≤ Real.pi * t ^ 2))
      exact hmul.trans hL2_m
    -- Combine `(max 0 (H z))² + (max 0 (-H z))² = (H z)² = ((L_hol z).re)²`!
    have hsum_H : (∫ z in Metric.ball (0 : ℂ) t, (max 0 (H z)) ^ 2) + (∫ z in Metric.ball (0 : ℂ) t, (max 0 (-H z)) ^ 2) =
        ∫ z in Metric.ball (0 : ℂ) t, ((L_hol z).re) ^ 2 := by
      have hi1 : IntegrableOn (fun z => (max 0 (H z)) ^ 2) (Metric.ball (0 : ℂ) t) volume :=
        ((hmax_H_cont.pow 2).integrableOn_compact (isCompact_closedBall 0 t')).mono_set (Metric.ball_subset_ball ht'_gt.le |>.trans ball_subset_closedBall)
      have hi2 : IntegrableOn (fun z => (max 0 (-H z)) ^ 2) (Metric.ball (0 : ℂ) t) volume :=
        ((hmax_negH_cont.pow 2).integrableOn_compact (isCompact_closedBall 0 t')).mono_set (Metric.ball_subset_ball ht'_gt.le |>.trans ball_subset_closedBall)
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz => ?_
      rw [hH_eq_Lre z (Metric.ball_subset_ball (by linarith) hz)]
      by_cases h : 0 ≤ (L_hol z).re
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · push_neg at h; rw [max_eq_left h.le, max_eq_right (by linarith)]; ring
    have hmul_sum : (Real.pi * t ^ 2)⁻¹ * (∫ z in Metric.ball (0 : ℂ) t, (max 0 (H z)) ^ 2) +
        (Real.pi * t ^ 2)⁻¹ * (∫ z in Metric.ball (0 : ℂ) t, (max 0 (-H z)) ^ 2) =
        (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) t, ((L_hol z).re) ^ 2 := by rw [← mul_add, hsum_H]
    linarith
  -- Step 5: Apply `norm_deriv_ge_one_of_harmonic_avg_sq_ge` → `1 ≤ ‖deriv L_hol 0‖` → `thm_1_2_angular_rigidity_unit_circle`!
  have hnorm_ge1 : 1 ≤ ‖deriv L_hol 0‖ :=
    norm_deriv_ge_one_of_harmonic_avg_sq_ge (by norm_num : (0 : ℝ) < 1 / 8)
      (hL_diff.mono (Metric.ball_subset_ball (by norm_num))) hL0 havg_ge
  rw [hdL0_norm] at hnorm_ge1
  -- Extend `σ` to arbitrary `f : ℂ → ℝ` via a fixed continuous extension? Even simpler: define `Λ f` on continuous `f`,
  -- WAIT: `thm_1_2_angular_rigidity_unit_circle` quantifies `∀ f g : ℂ → ℝ` WITHOUT `Continuous`!
  -- So prove `∃ u₀, ‖u₀‖ = 1 ∧ σ (fun u => ‖u - u₀‖ ^ 2) = 0` directly in 8 lines (the EXACT proof of `thm_1_2_angular_rigidity_unit_circle`, which is just ‖u - u₀‖² = 2 - 2 Re(u₀ u⁻¹) on 𝕋!!)!
  set c_mean : ℂ := ⟨σ (fun u => (invSafe u).re), σ (fun u => (invSafe u).im)⟩
  have hc_ge1 : 1 ≤ ‖c_mean‖ := hnorm_ge1
  have hc_pos : 0 < ‖c_mean‖ := lt_of_lt_of_le zero_lt_one hc_ge1
  set u₀ : ℂ := star c_mean / (‖c_mean‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]; rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_self hc_pos.ne']
  have hinvS_c : Continuous invSafe :=
    Complex.conjCLE.continuous.div (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).max continuous_const))
      (fun u => Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')
  have hσ_sq0 : σ (fun u => ‖u - u₀‖ ^ 2) = 0 := by
    -- On `𝕋`: `‖u - u₀‖² = 2 - 2 (u₀.re * (invSafe u).re - u₀.im * (invSafe u).im)` (since `u = (invSafe u)⁻¹ = star (invSafe u)` on `𝕋`!)!
    have hpt_T : ∀ u : ℂ, ‖u‖ = 1 → ‖u - u₀‖ ^ 2 = 2 - 2 * (u₀.re * (invSafe u).re - u₀.im * (invSafe u).im) := fun u hu => by
      have hinv_u : invSafe u = star u := by dsimp [invSafe]; rw [hu, one_pow, max_self, Complex.ofReal_one, div_one]
      rw [hinv_u, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu]; norm_num
      have hu02 : u₀.re ^ 2 + u₀.im ^ 2 = 1 := by rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu₀_norm]; norm_num
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination hu2 + hu02
    let ψ_lin : ℂ → ℝ := fun u => 2 + ((-2 * u₀.re) * (invSafe u).re + (2 * u₀.im) * (invSafe u).im)
    have hψl_c : Continuous ψ_lin := continuous_const.add ((continuous_const.mul (Complex.continuous_re.comp hinvS_c)).add (continuous_const.mul (Complex.continuous_im.comp hinvS_c)))
    have hsq_c : Continuous (fun u : ℂ => ‖u - u₀‖ ^ 2) := (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
    have hdiff_le : σ (fun u => ‖u - u₀‖ ^ 2) = σ ψ_lin := by
      have h1 := hσ_mono (fun u => ‖u - u₀‖ ^ 2 + (-1 : ℝ) * ψ_lin u) (hsq_c.add (continuous_const.mul hψl_c))
        (fun u hu => by dsimp [ψ_lin]; rw [hpt_T u hu]; linarith)
      have h2 := hσ_mono (fun u => ψ_lin u + (-1 : ℝ) * ‖u - u₀‖ ^ 2) (hψl_c.add (continuous_const.mul hsq_c))
        (fun u hu => by dsimp [ψ_lin]; rw [hpt_T u hu]; linarith)
      rw [hσ_add (fun u => ‖u - u₀‖ ^ 2) (fun u => (-1 : ℝ) * ψ_lin u) hsq_c (continuous_const.mul hψl_c),
        hσ_smul (-1) ψ_lin hψl_c] at h1
      rw [hσ_add ψ_lin (fun u => (-1 : ℝ) * ‖u - u₀‖ ^ 2) hψl_c (continuous_const.mul hsq_c),
        hσ_smul (-1) (fun u => ‖u - u₀‖ ^ 2) hsq_c] at h2
      linarith
    have hval_lin : σ ψ_lin = 2 - 2 * ‖c_mean‖ := by
      change (fun ψ => μ (fun p => ψ ((fun z => ((C_box / max ‖z‖ C_box : ℝ) : ℂ) * z) p.1)))
        (fun u => 2 + ((-2 * u₀.re) * (invSafe u).re + (2 * u₀.im) * (invSafe u).im)) = 2 - 2 * ‖c_mean‖
      rw [hσ_add (fun _ => (2 : ℝ)) (fun u => (-2 * u₀.re) * (invSafe u).re + (2 * u₀.im) * (invSafe u).im)
          continuous_const ((continuous_const.mul (Complex.continuous_re.comp hinvS_c)).add (continuous_const.mul (Complex.continuous_im.comp hinvS_c))),
        show (fun ψ => μ (fun p => ψ ((fun z => ((C_box / max ‖z‖ C_box : ℝ) : ℂ) * z) p.1))) (fun _ => (2 : ℝ)) = 2 by
          simpa [hσ_one] using hσ_smul 2 (fun _ => 1) continuous_const,
        hσ_add (fun u => (-2 * u₀.re) * (invSafe u).re) (fun u => (2 * u₀.im) * (invSafe u).im)
          (continuous_const.mul (Complex.continuous_re.comp hinvS_c)) (continuous_const.mul (Complex.continuous_im.comp hinvS_c)),
        hσ_smul (-2 * u₀.re) (fun u => (invSafe u).re) (Complex.continuous_re.comp hinvS_c),
        hσ_smul (2 * u₀.im) (fun u => (invSafe u).im) (Complex.continuous_im.comp hinvS_c)]
      have hu0_re : u₀.re = c_mean.re / ‖c_mean‖ := by dsimp [u₀]; rw [Complex.div_ofReal_re]; simp
      have hu0_im : u₀.im = -c_mean.im / ‖c_mean‖ := by dsimp [u₀]; rw [Complex.div_ofReal_im]; simp
      have hcsq : c_mean.re ^ 2 + c_mean.im ^ 2 = ‖c_mean‖ ^ 2 := by rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      rw [hu0_re, hu0_im]
      change 2 + (-2 * (c_mean.re / ‖c_mean‖) * c_mean.re + 2 * (-c_mean.im / ‖c_mean‖) * c_mean.im) = 2 - 2 * ‖c_mean‖
      field_simp [hc_pos.ne']; linarith [hcsq]
    have hnn := hσ_mono _ hsq_c (fun _ _ => sq_nonneg _)
    linarith
  -- Step 6: Conclude `μ φ = φ (u₀, A)` for EVERY continuous bounded `φ : ℂ × ℂ → ℝ`!
  refine ⟨u₀, hu₀_norm, fun φ hφ hbdd => ?_⟩
  rw [hμ_eq_σ φ hφ hbdd]
  let ψ : ℂ → ℝ := fun u => φ (u, A)
  have hψ_c : Continuous ψ := hφ.comp (continuous_id.prodMk continuous_const)
  -- For every `ε > 0`, `|ψ u - ψ u₀| ≤ ε + (2 M / δ²) * ‖u - u₀‖²` on `𝕋`!
  rcases hbdd with ⟨M, hM⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM (u₀, A))
  have hdiff_eps : ∀ ε > 0, |σ ψ - ψ u₀| ≤ ε := by
    intro ε hε
    obtain ⟨δu, hδu, hbu⟩ := Metric.continuousAt_iff.mp (hψ_c.continuousAt (x := u₀)) ε hε
    have hpt : ∀ u : ℂ, ‖u‖ = 1 → |ψ u - ψ u₀| ≤ ε + (2 * M / δu ^ 2) * ‖u - u₀‖ ^ 2 := fun u _ => by
      by_cases hd : ‖u - u₀‖ < δu
      · have h1 : |ψ u - ψ u₀| < ε := by simpa [Real.dist_eq] using hbu (by simpa [dist_eq_norm] using hd)
        linarith [show 0 ≤ (2 * M / δu ^ 2) * ‖u - u₀‖ ^ 2 by positivity]
      · push_neg at hd
        have h1 : |ψ u - ψ u₀| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM (u, A), hM (u₀, A)])
        have h2 : δu ^ 2 ≤ ‖u - u₀‖ ^ 2 := pow_le_pow_left₀ hδu.le hd 2
        have h3 : 2 * M ≤ (2 * M / δu ^ 2) * ‖u - u₀‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδu)]; nlinarith
        linarith
    have hconst : ∀ c : ℝ, (fun ψ => μ (fun p => ψ ((fun z => ((C_box / max ‖z‖ C_box : ℝ) : ℂ) * z) p.1))) (fun _ => c) = c := fun c => by
      simpa [hσ_one] using hσ_smul c (fun _ => 1) continuous_const
    have hσ_sq0' : (fun ψ => μ (fun p => ψ ((fun z => ((C_box / max ‖z‖ C_box : ℝ) : ℂ) * z) p.1))) (fun u => ‖u - u₀‖ ^ 2) = 0 := hσ_sq0
    have hsq_c : Continuous (fun u : ℂ => ‖u - u₀‖ ^ 2) := (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
    have hup := hσ_mono (fun u => (ε + (2 * M / δu ^ 2) * ‖u - u₀‖ ^ 2) + ((-1 : ℝ) * ψ u + ψ u₀))
      ((continuous_const.add (continuous_const.mul hsq_c)).add ((continuous_const.mul hψ_c).add continuous_const))
      (fun u hu => by linarith [(abs_le.mp (hpt u hu)).2])
    have hlo := hσ_mono (fun u => (ε + (2 * M / δu ^ 2) * ‖u - u₀‖ ^ 2) + (ψ u + (-ψ u₀)))
      ((continuous_const.add (continuous_const.mul hsq_c)).add (hψ_c.add continuous_const))
      (fun u hu => by linarith [(abs_le.mp (hpt u hu)).1])
    rw [hσ_add (fun u => ε + (2 * M / δu ^ 2) * ‖u - u₀‖ ^ 2) (fun u => (-1 : ℝ) * ψ u + ψ u₀)
        (continuous_const.add (continuous_const.mul hsq_c)) ((continuous_const.mul hψ_c).add continuous_const),
      hσ_add (fun _ => ε) (fun u => (2 * M / δu ^ 2) * ‖u - u₀‖ ^ 2) continuous_const (continuous_const.mul hsq_c),
      hconst ε, hσ_smul (2 * M / δu ^ 2) (fun u => ‖u - u₀‖ ^ 2) hsq_c, hσ_sq0', mul_zero, add_zero,
      hσ_add (fun u => (-1 : ℝ) * ψ u) (fun _ => ψ u₀) (continuous_const.mul hψ_c) continuous_const,
      hσ_smul (-1) ψ hψ_c, hconst (ψ u₀)] at hup
    rw [hσ_add (fun u => ε + (2 * M / δu ^ 2) * ‖u - u₀‖ ^ 2) (fun u => ψ u + (-ψ u₀))
        (continuous_const.add (continuous_const.mul hsq_c)) (hψ_c.add continuous_const),
      hσ_add (fun _ => ε) (fun u => (2 * M / δu ^ 2) * ‖u - u₀‖ ^ 2) continuous_const (continuous_const.mul hsq_c),
      hconst ε, hσ_smul (2 * M / δu ^ 2) (fun u => ‖u - u₀‖ ^ 2) hsq_c, hσ_sq0', mul_zero, add_zero,
      hσ_add ψ (fun _ => -ψ u₀) hψ_c continuous_const, hconst (-ψ u₀)] at hlo
    dsimp only [σ, clamp1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_contra hne
  have hpos : 0 < |σ ψ - ψ u₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith [hdiff_eps (|σ ψ - ψ u₀| / 2) (half_pos hpos)]

/-- **Theorem 1.2 (`thm:asymp`), Part 2(b) Weak-Convergence Subsequence Rigidity (Unconditional):**
    Exact discharge of `DualSmale.Paper.thm_1_2_rigidity_weak_subsequence`! -/
theorem thm_1_2_rigidity_weak_subsequence_unconditional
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
        μ φ = φ (u₀, Alim) := by
  -- Shift past `subseq k ≥ 2` and extract a schlicht-convergent further subsequence `τ` of `f (subseq (k0 + ·))`!
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (hsub.tendsto_atTop.eventually (Filter.eventually_ge_atTop 2))
  let s0 : ℕ → ℕ := fun k => subseq (k0 + k)
  have hs0_strict : StrictMono s0 := fun a b hab => hsub (Nat.add_lt_add_left hab k0)
  have hs0_ge2 : ∀ k, 2 ≤ s0 k := fun k => hk0 (k0 + k) (Nat.le_add_right k0 k)
  have hf_inj : ∀ k, InjOn (f (s0 k)) (Metric.ball 0 1) := fun k u₁ hu₁ u₂ hu₂ heq => by
    rw [← (hinv (s0 k) (hs0_ge2 k)).2.2.2.1 u₁ hu₁, ← (hinv (s0 k) (hs0_ge2 k)).2.2.2.1 u₂ hu₂, heq]
  have hf'0 : ∀ k, deriv (f (s0 k)) 0 = 1 := fun k => by
    have h1 := ((P (s0 k)).hasDerivAt (f (s0 k) 0)).comp (0 : ℂ) (((hinv (s0 k) (hs0_ge2 k)).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt)
    have hid : HasDerivAt (fun u => (P (s0 k)).eval (f (s0 k) u)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (hinv (s0 k) (hs0_ge2 k)).2.2.2.1)
    simpa [(hinv (s0 k) (hs0_ge2 k)).2.2.1, (hnorm (s0 k) (hs0_ge2 k)).2.2] using h1.unique hid
  obtain ⟨τ, g, hτ, _, _, _, _, hflim, _⟩ :=
    schlicht_compactness (fun k => f (s0 k)) (fun k => (hinv (s0 k) (hs0_ge2 k)).2.1) hf_inj
      (fun k => (hinv (s0 k) (hs0_ge2 k)).2.2.1) hf'0
  let s : ℕ → ℕ := s0 ∘ τ
  have hs_strict : StrictMono s := hs0_strict.comp hτ
  have hd_inf : Tendsto (fun k => (s k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs_strict.tendsto_atTop
  have hshift_k0 : Tendsto (fun k => k0 + τ k) atTop atTop :=
    ((tendsto_add_atTop_nat k0).congr (fun m => add_comm _ _)).comp hτ.tendsto_atTop
  exact thm_1_2_step1_angular_rigidity s (P ∘ s) (f ∘ s) (A ∘ s) (c₁ ∘ s) g Alim
    (fun k => hs0_ge2 (τ k)) hd_inf (fun k => hnorm (s k) (hs0_ge2 (τ k)))
    (fun k => hinv (s k) (hs0_ge2 (τ k))) (fun k => hsing (s k) (hs0_ge2 (τ k)))
    (hlim.comp hs_strict.tendsto_atTop) hflim (hAlim.comp hshift_k0)
    μ (fun φ hφ hbdd => (hweak φ hφ hbdd).comp hshift_k0)

end DualSmale.Proofs
end
end
