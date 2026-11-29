/-
DualSmale — Theorem 1.2 analytic & conformal cores (Section 5):
(1) Harnack inequality on tangent discs {|s - L| < L} via Schwarz–Pick on ℍ;
(2) Exact hyperbolic derivative of s ↦ exp(-(s - S)) and log(sinh(x - S) / (x - S)) / x → 1;
(3) Carathéodory Kernel Theorem (conformal radius convergence V_k → T via Koebe 1/4,
    Schlicht compactness, and Schwarz lemma);
(4) Theorem 1.2 Step 1 harmonic L² mean-square expansion avg_{B(0,t)} (Re L)² → |L'(0)|² / 4;
(5) Theorem 1.2 Step 2 radial homogeneity from ACF energy saturation → l(z) = l'(0) z;
(6) Cauchy iterated-derivative uniform convergence + Hurwitz minCritRadius → ∞.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.RightHalfPlaneTools
public import DualSmale.Proofs.RiemannMappingFull
public import DualSmale.Proofs.SchlichtAndKoebe
public import DualSmale.Proofs.MultiphasePlanar
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

/-! ### Part 1: Harnack Inequality on Tangent Discs `{|s - L| < L}` -/

/-- **Tangent-Disc Harnack Boundary Derivative Lower Bound (Theorem 1.2 Part 1, eq. line 673):**
    If `H : ℂ → ℂ` is holomorphic on `ball (L : ℂ) L` (`L > 0`) with `0 < (H s).re` on
    `ball (L : ℂ) L`, `(H 0).re = 0`, and `t ↦ (H (t : ℂ)).re` has derivative `h'0` at `0`,
    then for every real `x ∈ (0, 2 * L)`:
    `(1 - x / (2 * L)) * ((H (x : ℂ)).re / x) ≤ h'0`. -/
theorem harnack_tangent_disc_origin {L x h'0 : ℝ} (hL : 0 < L) (hx0 : 0 < x) (hx2L : x < 2 * L)
    {H : ℂ → ℂ} (hH_diff : DifferentiableOn ℂ H (Metric.ball (L : ℂ) L))
    (hH_pos : ∀ s ∈ Metric.ball (L : ℂ) L, 0 < (H s).re)
    (hH0_re : (H 0).re = 0)
    (hH_deriv0 : HasDerivAt (fun t : ℝ => (H (t : ℂ)).re) h'0 0) :
    (1 - x / (2 * L)) * ((H (x : ℂ)).re / x) ≤ h'0 := by
  -- Map `rightHalfPlane → ball (L : ℂ) L` via `ψ(w) = 2 L w / (w + 2 L)`.
  let ψ : ℂ → ℂ := fun w => ((2 * L : ℝ) : ℂ) * w / (w + ((2 * L : ℝ) : ℂ))
  have hψ_den : ∀ w ∈ rightHalfPlane, w + ((2 * L : ℝ) : ℂ) ≠ 0 := fun w hw h0 => by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hw_pos : 0 < w.re := hw
    linarith
  have hψ_maps : MapsTo ψ rightHalfPlane (Metric.ball (L : ℂ) L) := by
    intro w hw
    have hw_pos : 0 < w.re := hw
    have hden := hψ_den w hw
    rw [mem_ball, dist_eq_norm]
    have hsub : ψ w - (L : ℂ) = (L : ℂ) * ((w - ((2 * L : ℝ) : ℂ)) / (w + ((2 * L : ℝ) : ℂ))) := by
      dsimp [ψ]; field_simp [hden]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, norm_div]
    have hlt : ‖w - ((2 * L : ℝ) : ℂ)‖ < ‖w + ((2 * L : ℝ) : ℂ)‖ := by
      have hsq : ‖w + ((2 * L : ℝ) : ℂ)‖ ^ 2 - ‖w - ((2 * L : ℝ) : ℂ)‖ ^ 2 = 8 * L * w.re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero]
        ring
      have hpos : 0 < 8 * L * w.re := by positivity
      nlinarith [norm_nonneg (w + ((2 * L : ℝ) : ℂ)), norm_nonneg (w - ((2 * L : ℝ) : ℂ))]
    have hdiv_lt : ‖w - ((2 * L : ℝ) : ℂ)‖ / ‖w + ((2 * L : ℝ) : ℂ)‖ < 1 :=
      (div_lt_one (norm_pos_iff.mpr hden)).mpr hlt
    nlinarith
  have hψ_diff : DifferentiableOn ℂ ψ rightHalfPlane :=
    ((differentiableOn_const _).mul differentiableOn_id).div
      (differentiableOn_id.add (differentiableOn_const _)) hψ_den
  let G : ℂ → ℂ := H ∘ ψ
  have hG_diff : DifferentiableOn ℂ G rightHalfPlane := hH_diff.comp hψ_diff hψ_maps
  have hG_rhp : ∀ w ∈ rightHalfPlane, 0 < (G w).re := fun w hw => hH_pos _ (hψ_maps hw)
  -- Set `w₂ := x / (1 - x / (2 * L)) > 0`; then `ψ w₂ = x`!
  have h1mx : 0 < 1 - x / (2 * L) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hx2L
  set w₂ : ℝ := x / (1 - x / (2 * L))
  have hw₂_pos : 0 < w₂ := div_pos hx0 h1mx
  have hψ_w₂ : ψ (w₂ : ℂ) = (x : ℂ) := by
    dsimp [ψ, w₂]
    have hden_r : x / (1 - x / (2 * L)) + 2 * L ≠ 0 := by positivity
    have hden_c : ((x / (1 - x / (2 * L)) : ℝ) : ℂ) + ((2 * L : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hden_r
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_div]
    congr 1
    field_simp [h1mx.ne', hL.ne']
    ring
  -- For every `ε ∈ (0, w₂)`, apply `schwarz_pick_rhp` + `abs_re_sub_div_add_le_rhp_cayley` to `(w₂, ε)`!
  have hineq_eps : ∀ ε : ℝ, 0 < ε → ε < w₂ →
      (H (x : ℂ)).re / w₂ ≤ (G (ε : ℂ)).re / ε := by
    intro ε hε0 hεw
    have hsp := schwarz_pick_rhp hG_diff hG_rhp (z := (w₂ : ℂ)) (w := (ε : ℂ))
      (by simpa [rightHalfPlane] using hw₂_pos) (by simpa [rightHalfPlane] using hε0)
    have hlow := abs_re_sub_div_add_le_rhp_cayley
      (hG_rhp (w₂ : ℂ) (by simpa [rightHalfPlane] using hw₂_pos))
      (hG_rhp (ε : ℂ) (by simpa [rightHalfPlane] using hε0))
    have hcomb := hlow.trans hsp
    have hrhs_eq : ‖((w₂ : ℂ) - (ε : ℂ)) / ((w₂ : ℂ) + star (ε : ℂ))‖ = (w₂ - ε) / (w₂ + ε) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_add,
        ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
    rw [hrhs_eq] at hcomb
    have hg1 := hG_rhp (w₂ : ℂ) (by simpa [rightHalfPlane] using hw₂_pos)
    have hg2 := hG_rhp (ε : ℂ) (by simpa [rightHalfPlane] using hε0)
    have hsub_le : ((G (w₂ : ℂ)).re - (G (ε : ℂ)).re) / ((G (w₂ : ℂ)).re + (G (ε : ℂ)).re) ≤
        (w₂ - ε) / (w₂ + ε) := by
      have h1 : ((G (w₂ : ℂ)).re - (G (ε : ℂ)).re) / ((G (w₂ : ℂ)).re + (G (ε : ℂ)).re) ≤
          |(G (w₂ : ℂ)).re - (G (ε : ℂ)).re| / ((G (w₂ : ℂ)).re + (G (ε : ℂ)).re) :=
        div_le_div_of_nonneg_right (le_abs_self _) (by linarith [hg1, hg2])
      exact h1.trans hcomb
    have hcross := (div_le_div_iff₀ (by linarith) (by linarith)).mp hsub_le
    have hG_w2 : G (w₂ : ℂ) = H (x : ℂ) := by dsimp [G]; rw [hψ_w₂]
    rw [hG_w2] at hcross
    rw [div_le_div_iff₀ hw₂_pos hε0]
    nlinarith
  -- Compute `lim_{ε ↓ 0} (G ε).re / ε = h'0` (since `ψ'(0) = 1`)!
  have hψ_real : ∀ ε : ℝ, 0 < ε → ψ (ε : ℂ) = ((2 * L * ε / (ε + 2 * L) : ℝ) : ℂ) := fun ε _ => by
    dsimp [ψ]; rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_div]
  have hG_deriv0 : HasDerivAt (fun ε : ℝ => (H ((2 * L * ε / (ε + 2 * L) : ℝ) : ℂ)).re) h'0 0 := by
    have hφ : HasDerivAt (fun ε : ℝ => 2 * L * ε / (ε + 2 * L)) 1 0 := by
      have hnum : HasDerivAt (fun ε : ℝ => 2 * L * ε) (2 * L) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * L)
      have hden : HasDerivAt (fun ε : ℝ => ε + 2 * L) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const (2 * L)
      have hq := hnum.div hden (by linarith)
      convert hq using 1; field_simp [hL.ne']; ring
    have hφ0 : (fun ε : ℝ => 2 * L * ε / (ε + 2 * L)) 0 = 0 := by simp
    have hcomp := (hφ0 ▸ hH_deriv0).comp (0 : ℝ) hφ
    simpa [Function.comp_def, mul_one] using hcomp
  have hslope_lim : Tendsto (fun ε : ℝ => (G (ε : ℂ)).re / ε) (𝓝[>] 0) (𝓝 h'0) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hG_deriv0).mono_left
      (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp : 0 < ε := Set.mem_Ioi.mp hε
    simp [G, hψ_real ε hεp, hH0_re, div_eq_inv_mul]
  have hfinal : (H (x : ℂ)).re / w₂ ≤ h'0 :=
    ge_of_tendsto hslope_lim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hw₂_pos) fun ε hε => hineq_eps ε hε.1 hε.2)
  have hrew : (1 - x / (2 * L)) * ((H (x : ℂ)).re / x) = (H (x : ℂ)).re / w₂ := by
    dsimp [w₂]; field_simp [hx0.ne', h1mx.ne']
  linarith

/-! ### Part 2: Hyperbolic Derivative of `s ↦ exp(-(s - S))` & Asymptotic Limit -/

/-- Exact hyperbolic derivative of `F(s) = exp(-(s - S))` from `{Re s > S}` to `𝔻` at real
    `x > S`: `(2 (x - S)) * ‖F'(x)‖ / (1 - ‖F(x)‖²) = (x - S) / Real.sinh (x - S)`, and
    `log(Real.sinh (x - S) / (x - S)) / x → 1` as `x → ∞`! -/
theorem hyperbolic_deriv_exp_halfplane (S : ℝ) :
    (∀ x : ℝ, S < x →
      (2 * (x - S)) * Real.exp (-(x - S)) / (1 - Real.exp (-(x - S)) ^ 2) =
        (x - S) / Real.sinh (x - S)) ∧
    Tendsto (fun x : ℝ => Real.log (Real.sinh (x - S) / (x - S)) / x) atTop (𝓝 1) := by
  constructor
  · intro x hx
    have hpos : 0 < x - S := sub_pos.mpr hx
    have hsh : Real.sinh (x - S) = (Real.exp (x - S) - Real.exp (-(x - S))) / 2 := Real.sinh_eq (x - S)
    have hsh_pos : 0 < Real.sinh (x - S) := Real.sinh_pos_iff.mpr hpos
    have hexp_pos : 0 < Real.exp (-(x - S)) := Real.exp_pos _
    have hprod : Real.exp (x - S) * Real.exp (-(x - S)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hden_eq : 1 - Real.exp (-(x - S)) ^ 2 = 2 * Real.exp (-(x - S)) * Real.sinh (x - S) := by
      rw [hsh]; linear_combination -hprod
    rw [hden_eq]
    field_simp [hexp_pos.ne', hsh_pos.ne']
  · -- Write `sinh u / u = exp u * ((1 - exp (-2 u)) / (2 u))`, so
    -- `log(sinh u / u) / x = (x - S) / x + log(1 - exp(-2(x-S))) / x - log(2(x-S)) / x → 1 + 0 - 0 = 1`!
    have ht1 : Tendsto (fun x : ℝ => (x - S) / x) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ => 1 - S / x) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    have ht2 : Tendsto (fun x : ℝ => Real.log (1 - Real.exp (-2 * (x - S))) / x) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun x : ℝ => Real.exp (-2 * (x - S))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun x : ℝ => -2 * (x - S)) atTop atBot := by
          have hsub : Tendsto (fun x : ℝ => x - S) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
          exact Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) hsub
        exact Real.tendsto_exp_atBot.comp hneg
      have hlog0 : Tendsto (fun x : ℝ => Real.log (1 - Real.exp (-2 * (x - S)))) atTop (𝓝 (Real.log (1 - 0))) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.sub hexp0)
      rw [sub_zero, Real.log_one] at hlog0
      exact hlog0.div_atTop tendsto_id
    have ht3 : Tendsto (fun x : ℝ => Real.log (2 * (x - S)) / x) atTop (𝓝 0) := by
      -- For `x > max (|S| + 1) 1`, `2 (x - S) ≤ 4 x`, so `0 ≤ log(2(x - S)) ≤ 2 √(4 x) = 4 √x`!
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun x : ℝ => 4 / Real.sqrt x) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
      · filter_upwards [Filter.eventually_gt_atTop (max (S + 1) 1)] with x hx
        have hx1 : 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
        have hxS : S + 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
        exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
      · filter_upwards [Filter.eventually_gt_atTop (max (|S| + 1) 1)] with x hx
        have hxS : |S| + 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
        have hx_pos : 0 < x := by linarith [abs_nonneg S]
        have h2xS_pos : 0 < 2 * (x - S) := by linarith [le_abs_self S, neg_abs_le S]
        have h2xS_le : 2 * (x - S) ≤ 4 * x := by linarith [le_abs_self S, neg_abs_le S]
        have hlog_le : Real.log (2 * (x - S)) ≤ 4 * Real.sqrt x := by
          have h1 : Real.log (Real.sqrt (2 * (x - S))) ≤ Real.sqrt (2 * (x - S)) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h2xS_pos)
          have h2 : Real.log (2 * (x - S)) = 2 * Real.log (Real.sqrt (2 * (x - S))) := by
            rw [show (2 : ℝ) * Real.log (Real.sqrt (2 * (x - S))) =
              ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (2 * (x - S))) by norm_num,
              ← Real.log_pow, Real.sq_sqrt h2xS_pos.le]
          have h3 : Real.sqrt (2 * (x - S)) ≤ 2 * Real.sqrt x := by
            calc Real.sqrt (2 * (x - S)) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt h2xS_le
              _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
              _ = 2 * Real.sqrt x := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        rw [div_le_div_iff₀ hx_pos (Real.sqrt_pos.mpr hx_pos)]
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        nlinarith [Real.sqrt_nonneg x]
    have hcomb := (ht1.add ht2).sub ht3
    rw [add_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max (S + 1) 1)] with x hx
    have hxS : 0 < x - S := by linarith [lt_of_le_of_lt (le_max_left _ _) hx]
    have h1me : 0 < 1 - Real.exp (-2 * (x - S)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hsh_fac : Real.sinh (x - S) / (x - S) =
        Real.exp (x - S) * ((1 - Real.exp (-2 * (x - S))) / (2 * (x - S))) := by
      rw [Real.sinh_eq]
      have hprod : Real.exp (x - S) * Real.exp (-2 * (x - S)) = Real.exp (-(x - S)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hprod, div_div]; ring
    rw [hsh_fac, Real.log_mul (Real.exp_pos _).ne' (div_pos h1me (by positivity)).ne',
      Real.log_exp, Real.log_div h1me.ne' (by positivity)]
    ring

/-! ### Part 3: Carathéodory's Kernel Theorem (Conformal Radius Convergence) -/

/-- **Carathéodory's Kernel Theorem (Conformal Radius Convergence, Theorem 1.2 Part 1):**
    Suppose `V_k` and `T` are open subsets of `ℂ` containing `ball y₀ r₀` (`r₀ > 0`) and omitting `0`,
    uniformized by biholomorphisms `ψ_k : ball 0 1 ≃ V_k` (`ψ_k 0 = y₀`, `deriv ψ_k 0 = R_k > 0`)
    and `ψ : ball 0 1 ≃ T` (`ψ 0 = y₀`, `deriv ψ 0 = R > 0`), with inverses `φ_k, φ`.
    If (1) every compact connected `K ⊆ T` containing `y₀` eventually lies in `V_k`, and
    (2) every locally uniform limit `g` on `ball 0 1` of a subsequence of `ψ_k` maps `ball 0 1` into `T`,
    then **`R_k → R`** (and `ψ_k → ψ` locally uniformly on `ball 0 1`)! -/
theorem caratheodory_conformal_radius_convergence
    {y₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (V : ℕ → Set ℂ) (T : Set ℂ)
    (hV_open : ∀ k, IsOpen (V k)) (hT_open : IsOpen T)
    (hV_ball : ∀ k, Metric.ball y₀ r₀ ⊆ V k) (hV_no0 : ∀ k, (0 : ℂ) ∉ V k)
    (ψ φ : ℕ → ℂ → ℂ) (R : ℕ → ℝ) (hR_pos : ∀ k, 0 < R k)
    (hψ_diff : ∀ k, DifferentiableOn ℂ (ψ k) (Metric.ball 0 1))
    (hφ_diff : ∀ k, DifferentiableOn ℂ (φ k) (V k))
    (hψ_bij : ∀ k, BijOn (ψ k) (Metric.ball 0 1) (V k))
    (hφ_bij : ∀ k, BijOn (φ k) (V k) (Metric.ball 0 1))
    (hφψ : ∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ k (ψ k z) = z)
    (hψφ : ∀ k, ∀ w ∈ V k, ψ k (φ k w) = w)
    (hψ0 : ∀ k, ψ k 0 = y₀) (hdψ0 : ∀ k, deriv (ψ k) 0 = (R k : ℂ))
    (ψT φT : ℂ → ℂ) (RT : ℝ) (hRT_pos : 0 < RT)
    (hψT_diff : DifferentiableOn ℂ ψT (Metric.ball 0 1))
    (hφT_diff : DifferentiableOn ℂ φT T)
    (hψT_bij : BijOn ψT (Metric.ball 0 1) T)
    (hφT_bij : BijOn φT T (Metric.ball 0 1))
    (hφTψT : ∀ z ∈ Metric.ball (0 : ℂ) 1, φT (ψT z) = z)
    (hψTφT : ∀ w ∈ T, ψT (φT w) = w)
    (hψT0 : ψT 0 = y₀) (hdψT0 : deriv ψT 0 = (RT : ℂ))
    (hkernel_lo : ∀ K : Set ℂ, IsCompact K → IsConnected K → y₀ ∈ K → K ⊆ T →
      ∀ᶠ k in atTop, K ⊆ V k)
    (hkernel_hi : ∀ (sub : ℕ → ℕ) (g : ℂ → ℂ), StrictMono sub →
      DifferentiableOn ℂ g (Metric.ball 0 1) → InjOn g (Metric.ball 0 1) →
      TendstoLocallyUniformlyOn (fun m => ψ (sub m)) g atTop (Metric.ball 0 1) →
      MapsTo g (Metric.ball 0 1) T) :
    Tendsto R atTop (𝓝 RT) := by
  -- Step 1: Uniform bounds `r₀ ≤ R k ≤ 4 * ‖y₀‖`!
  have hR_le : ∀ k, R k ≤ 4 * ‖y₀‖ := fun k => by
    have hk := koebe_quarter_general zero_lt_one (hψ_diff k) (hψ_bij k).injOn
    rw [hψ0 k, hdψ0 k, Complex.norm_real, Real.norm_of_nonneg (hR_pos k).le, one_mul] at hk
    by_contra hgt; push_neg at hgt
    have h0_in : (0 : ℂ) ∈ Metric.ball y₀ (R k / 4) := by
      rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]; linarith
    rcases hk h0_in with ⟨z, hzB, hfz⟩
    exact hV_no0 k (hfz ▸ (hψ_bij k).mapsTo hzB)
  have hR_ge : ∀ k, r₀ ≤ R k := fun k => by
    let h : ℂ → ℂ := fun z => φ k (y₀ + (r₀ : ℂ) * z)
    have hmaps_lin : MapsTo (fun z : ℂ => y₀ + (r₀ : ℂ) * z) (Metric.ball 0 1) (V k) := fun z hz =>
      hV_ball k (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr₀.le]
        have hz1 := mem_ball_zero_iff.mp hz; nlinarith)
    have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
      (hφ_diff k).comp ((differentiableOn_const y₀).add ((differentiableOn_const (r₀ : ℂ)).mul differentiableOn_id)) hmaps_lin
    have hh_maps : MapsTo h (Metric.ball 0 1) (Metric.ball 0 1) :=
      (hφ_bij k).mapsTo.comp hmaps_lin
    have hh0 : h 0 = 0 := by
      dsimp [h]; rw [mul_zero, add_zero, ← hψ0 k, hφψ k 0 (mem_ball_self zero_lt_one)]
    have hsch := Complex.norm_deriv_le_one_of_mapsTo_ball hh_diff
      (hh_maps.mono_right (by rw [hh0]; exact ball_subset_closedBall)) zero_lt_one
    -- Compute `deriv h 0 = (r₀ : ℂ) / (R k : ℂ)`!
    have hdφ : deriv (φ k) y₀ = ((R k : ℂ))⁻¹ := by
      have hψd := ((hψ_diff k).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      rw [hdψ0 k] at hψd
      have hφd := ((hφ_diff k).differentiableAt ((hV_open k).mem_nhds (hψ0 k ▸ (hψ_bij k).mapsTo (mem_ball_self zero_lt_one)))).hasDerivAt
      have hcomp := (hψ0 k ▸ hφd).comp (0 : ℂ) hψd
      have hev : (fun z => φ k (ψ k z)) =ᶠ[𝓝 (0 : ℂ)] id :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) (hφψ k)
      have hprod : deriv (φ k) y₀ * (R k : ℂ) = 1 := by
        have h1 : deriv (φ k) (ψ k 0) * (R k : ℂ) = 1 := by
          simpa [Function.comp_def] using (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (0 : ℂ))
        rwa [hψ0 k] at h1
      exact eq_inv_of_mul_eq_one_left hprod
    have hdh0 : deriv h 0 = ((r₀ / R k : ℝ) : ℂ) := by
      have hφd := ((hφ_diff k).differentiableAt ((hV_open k).mem_nhds (hV_ball k (mem_ball_self hr₀)))).hasDerivAt
      have hlin : HasDerivAt (fun z : ℂ => y₀ + (r₀ : ℂ) * z) (r₀ : ℂ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (r₀ : ℂ)).const_add y₀
      have hlin0 : (fun z : ℂ => y₀ + (r₀ : ℂ) * z) 0 = y₀ := by simp
      have hcomp := (hlin0 ▸ hφd).comp (0 : ℂ) hlin
      change deriv h 0 = _
      rw [show deriv h 0 = deriv (φ k) y₀ * (r₀ : ℂ) from by simpa [h, Function.comp_def] using hcomp.deriv, hdφ, Complex.ofReal_div]
      ring
    rw [hdh0, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr₀.le (hR_pos k).le),
      div_le_one (hR_pos k)] at hsch
    exact hsch
  -- Step 2: Every subsequence of `R` has a further subsequence converging to `RT`!
  have hsub_to_RT : ∀ (sub : ℕ → ℕ), StrictMono sub →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun m => R (sub (τ m))) atTop (𝓝 RT) := by
    intro sub hsub
    obtain ⟨R_inf, hR_inf_mem, τ₁, hτ₁_mono, hR_lim⟩ :=
      (isCompact_Icc (a := r₀) (b := 4 * ‖y₀‖)).tendsto_subseq
        (fun m => ⟨hR_ge (sub m), hR_le (sub m)⟩)
    have hR_inf_pos : 0 < R_inf := lt_of_lt_of_le hr₀ hR_inf_mem.1
    -- Normalize `f_m(z) := (ψ (sub (τ₁ m)) z - y₀) / R (sub (τ₁ m))` and apply `schlicht_compactness`!
    let f_seq : ℕ → ℂ → ℂ := fun m z => (ψ (sub (τ₁ m)) z - y₀) / (R (sub (τ₁ m)) : ℂ)
    have hf_diff : ∀ m, DifferentiableOn ℂ (f_seq m) (Metric.ball 0 1) := fun m =>
      ((hψ_diff _).sub (differentiableOn_const y₀)).div_const _
    have hf_inj : ∀ m, InjOn (f_seq m) (Metric.ball 0 1) := fun m z₁ hz₁ z₂ hz₂ heq =>
      (hψ_bij _).injOn hz₁ hz₂ (sub_left_inj.mp
        ((div_left_inj' (Complex.ofReal_ne_zero.mpr (hR_pos _).ne')).mp heq))
    have hf0 : ∀ m, f_seq m 0 = 0 := fun m => by simp [f_seq, hψ0]
    have hdf0 : ∀ m, deriv (f_seq m) 0 = 1 := fun m => by
      have hψd := ((hψ_diff (sub (τ₁ m))).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have h1 := ((hψd.sub_const y₀).div_const (R (sub (τ₁ m)) : ℂ)).deriv
      change deriv (f_seq m) 0 = 1
      rw [h1, hdψ0, div_self (Complex.ofReal_ne_zero.mpr (hR_pos _).ne')]
    obtain ⟨τ₂, g₀, hτ₂_mono, hg₀_diff, hg₀_inj, hg₀0, hdg₀0, hg₀_lim, _⟩ :=
      schlicht_compactness f_seq hf_diff hf_inj hf0 hdf0
    let τ : ℕ → ℕ := τ₁ ∘ τ₂
    have hτ_mono : StrictMono τ := hτ₁_mono.comp hτ₂_mono
    have hR_sub : Tendsto (fun m => R (sub (τ m))) atTop (𝓝 R_inf) := hR_lim.comp hτ₂_mono.tendsto_atTop
    let g : ℂ → ℂ := fun z => y₀ + (R_inf : ℂ) * g₀ z
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
      (differentiableOn_const y₀).add ((differentiableOn_const (R_inf : ℂ)).mul hg₀_diff)
    have hg_inj : InjOn g (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq =>
      hg₀_inj hz₁ hz₂ (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR_inf_pos.ne') (add_left_cancel heq))
    have hg_lim : TendstoLocallyUniformlyOn (fun m => ψ (sub (τ m))) g atTop (Metric.ball 0 1) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
      intro K hKB hKcomp
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hg₀_lim K hKB hKcomp
      -- `ψ (sub (τ m)) z = y₀ + R (sub (τ m)) * f_seq (τ₂ m) z → y₀ + R_inf * g₀ z` uniformly on compact `K`!
      obtain ⟨M, hM⟩ := (hKcomp.image_of_continuousOn (hg₀_diff.continuousOn.mono hKB)).isBounded.subset_closedBall (0 : ℂ)
      let M' : ℝ := max M 1
      have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hev1 := Metric.tendstoUniformlyOn_iff.mp hunif (ε / (2 * (R_inf + 1))) (by positivity)
      have hev2 := (Metric.tendsto_atTop.mp hR_sub) (min 1 (ε / (2 * M'))) (lt_min zero_lt_one (by positivity))
      obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev1
      rcases hev2 with ⟨N2, hN2⟩
      filter_upwards [Filter.eventually_ge_atTop (max N1 N2)] with m hm z hz
      have h1 : ‖g₀ z - f_seq (τ₂ m) z‖ < ε / (2 * (R_inf + 1)) := by
        simpa [dist_eq_norm] using hN1 m (le_trans (le_max_left N1 N2) hm) z hz
      have h2 : |R (sub (τ m)) - R_inf| < min 1 (ε / (2 * M')) := by
        simpa [Real.dist_eq] using hN2 m (le_trans (le_max_right N1 N2) hm)
      have hR_le_sum : R (sub (τ m)) < R_inf + 1 := by linarith [(abs_lt.mp (lt_of_lt_of_le h2 (min_le_left _ _))).2]
      have hψ_eq : ψ (sub (τ m)) z = y₀ + (R (sub (τ m)) : ℂ) * f_seq (τ₂ m) z := by
        dsimp [f_seq, τ]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hR_pos _).ne'), add_sub_cancel]
      rw [dist_eq_norm, hψ_eq]
      have hdiff : g z - (y₀ + (R (sub (τ m)) : ℂ) * f_seq (τ₂ m) z) =
          (((R_inf - R (sub (τ m)) : ℝ) : ℂ) * g₀ z) +
          ((R (sub (τ m)) : ℂ) * (g₀ z - f_seq (τ₂ m) z)) := by dsimp [g]; push_cast; ring
      rw [hdiff]
      have hgz_le : ‖g₀ z‖ ≤ M' :=
        (mem_closedBall_zero_iff.mp (hM ⟨z, hz, rfl⟩)).trans (le_max_left M 1)
      have ht1 : ‖((R_inf - R (sub (τ m)) : ℝ) : ℂ) * g₀ z‖ < ε / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        have ha : |R (sub (τ m)) - R_inf| < ε / (2 * M') := lt_of_lt_of_le h2 (min_le_right _ _)
        have hmul : |R (sub (τ m)) - R_inf| * M' < ε / 2 := by
          have := (lt_div_iff₀ (by positivity : 0 < 2 * M')).mp ha; linarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hgz_le (abs_nonneg _)) hmul
      have ht2 : ‖(R (sub (τ m)) : ℂ) * (g₀ z - f_seq (τ₂ m) z)‖ < ε / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR_pos _).le]
        have hmul : (R_inf + 1) * ‖g₀ z - f_seq (τ₂ m) z‖ < ε / 2 := by
          have := (lt_div_iff₀ (by positivity : 0 < 2 * (R_inf + 1))).mp h1; linarith
        nlinarith [norm_nonneg (g₀ z - f_seq (τ₂ m) z)]
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    -- Upper bound `R_inf ≤ RT` from `hkernel_hi` + Schwarz lemma on `φT ∘ g`!
    have hR_inf_le : R_inf ≤ RT := by
      have hg_maps : MapsTo g (Metric.ball 0 1) T :=
        hkernel_hi (sub ∘ τ) g (hsub.comp hτ_mono) hg_diff hg_inj hg_lim
      have hcomp_diff : DifferentiableOn ℂ (φT ∘ g) (Metric.ball 0 1) := hφT_diff.comp hg_diff hg_maps
      have hcomp_maps : MapsTo (φT ∘ g) (Metric.ball 0 1) (Metric.ball 0 1) := hφT_bij.mapsTo.comp hg_maps
      have hcomp0 : (φT ∘ g) 0 = 0 := by
        simp [Function.comp_def, g, hg₀0, ← hψT0, hφTψT 0 (mem_ball_self zero_lt_one)]
      have hsch := Complex.norm_deriv_le_one_of_mapsTo_ball hcomp_diff
        (hcomp_maps.mono_right (by rw [hcomp0]; exact ball_subset_closedBall)) zero_lt_one
      have hdφT : deriv φT y₀ = ((RT : ℂ))⁻¹ := by
        have hψd := (hψT_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
        rw [hdψT0] at hψd
        have hφd := (hφT_diff.differentiableAt (hT_open.mem_nhds (hψT0 ▸ hψT_bij.mapsTo (mem_ball_self zero_lt_one)))).hasDerivAt
        have hcomp := (hψT0 ▸ hφd).comp (0 : ℂ) hψd
        have hev : (fun z => φT (ψT z)) =ᶠ[𝓝 (0 : ℂ)] id :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hφTψT
        have hprod : deriv φT y₀ * (RT : ℂ) = 1 := by
          have h1 : deriv φT (ψT 0) * (RT : ℂ) = 1 := by
            simpa [Function.comp_def] using (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (0 : ℂ))
          rwa [hψT0] at h1
        exact eq_inv_of_mul_eq_one_left hprod
      have hdg0 : HasDerivAt g (R_inf : ℂ) 0 := by
        have h1 := (hg₀_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
        rw [hdg₀0] at h1
        simpa [g] using (h1.const_mul (R_inf : ℂ)).const_add y₀
      have hg0 : g 0 = y₀ := by simp [g, hg₀0]
      have hφTd := (hφT_diff.differentiableAt (hT_open.mem_nhds (hg0 ▸ hg_maps (mem_ball_self zero_lt_one)))).hasDerivAt
      have hcomp_d := (hg0 ▸ hφTd).comp (0 : ℂ) hdg0
      rw [hcomp_d.deriv, hg0, hdφT, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hRT_pos.le, Real.norm_of_nonneg hR_inf_pos.le, ← div_eq_inv_mul,
        div_le_one hRT_pos] at hsch
      exact hsch
    -- Lower bound `RT ≤ R_inf` from `hkernel_lo` + Schwarz lemma on `φ k ∘ (z ↦ ψT (ρ * z))`!
    have hRT_le : RT ≤ R_inf := by
      suffices ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ρ * RT ≤ R_inf by
        by_contra hlt; push_neg at hlt
        let ρ : ℝ := (R_inf / RT + 1) / 2
        have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
        have hρ1 : ρ < 1 := by dsimp [ρ]; have : R_inf / RT < 1 := (div_lt_one hRT_pos).mpr hlt; linarith
        have h1 := this ρ hρ0 hρ1
        dsimp [ρ] at h1
        have : (R_inf / RT + 1) / 2 * RT = (R_inf + RT) / 2 := by field_simp [hRT_pos.ne']
        linarith
      intro ρ hρ0 hρ1
      let K : Set ℂ := ψT '' Metric.closedBall (0 : ℂ) ρ
      have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
        (hψT_diff.continuousOn.mono (closedBall_subset_ball hρ1))
      have hK_conn : IsConnected K :=
        ⟨⟨y₀, 0, mem_closedBall_self hρ0.le, hψT0⟩,
          (convex_closedBall (0 : ℂ) ρ).isPreconnected.image ψT (hψT_diff.continuousOn.mono (closedBall_subset_ball hρ1))⟩
      have hK_sub : K ⊆ T := (image_mono (closedBall_subset_ball hρ1)).trans hψT_bij.mapsTo.image_subset
      have hev_K : ∀ᶠ m in atTop, K ⊆ V (sub (τ m)) :=
        (hsub.comp hτ_mono).tendsto_atTop.eventually
          (hkernel_lo K hK_comp hK_conn ⟨0, mem_closedBall_self hρ0.le, hψT0⟩ hK_sub)
      have hev_le : ∀ᶠ m in atTop, ρ * RT ≤ R (sub (τ m)) := by
        filter_upwards [hev_K] with m hmK
        let k := sub (τ m)
        let h : ℂ → ℂ := fun z => φ k (ψT ((ρ : ℂ) * z))
        have hmaps_ρ : MapsTo (fun z : ℂ => ψT ((ρ : ℂ) * z)) (Metric.ball 0 1) (V k) := fun z hz =>
          hmK ⟨(ρ : ℂ) * z, by
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
            nlinarith [mem_ball_zero_iff.mp hz], rfl⟩
        have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
          (hφ_diff k).comp (hψT_diff.comp ((differentiableOn_const (ρ : ℂ)).mul differentiableOn_id)
            (fun z hz => by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
              nlinarith [mem_ball_zero_iff.mp hz])) hmaps_ρ
        have hh_maps : MapsTo h (Metric.ball 0 1) (Metric.ball 0 1) := (hφ_bij k).mapsTo.comp hmaps_ρ
        have hh0 : h 0 = 0 := by
          dsimp [h]; rw [mul_zero, hψT0, ← hψ0 k, hφψ k 0 (mem_ball_self zero_lt_one)]
        have hsch := Complex.norm_deriv_le_one_of_mapsTo_ball hh_diff
          (hh_maps.mono_right (by rw [hh0]; exact ball_subset_closedBall)) zero_lt_one
        have hdφ : deriv (φ k) y₀ = ((R k : ℂ))⁻¹ := by
          have hψd := ((hψ_diff k).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
          rw [hdψ0 k] at hψd
          have hφd := ((hφ_diff k).differentiableAt ((hV_open k).mem_nhds (hψ0 k ▸ (hψ_bij k).mapsTo (mem_ball_self zero_lt_one)))).hasDerivAt
          have hcomp := (hψ0 k ▸ hφd).comp (0 : ℂ) hψd
          have hev : (fun z => φ k (ψ k z)) =ᶠ[𝓝 (0 : ℂ)] id :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) (hφψ k)
          have hprod : deriv (φ k) y₀ * (R k : ℂ) = 1 := by
            have h1 : deriv (φ k) (ψ k 0) * (R k : ℂ) = 1 := by
              simpa [Function.comp_def] using (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (0 : ℂ))
            rwa [hψ0 k] at h1
          exact eq_inv_of_mul_eq_one_left hprod
        have hdh0 : deriv h 0 = ((ρ * RT / R k : ℝ) : ℂ) := by
          have hψTd := (hψT_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
          rw [hdψT0] at hψTd
          have hmul_d : HasDerivAt (fun z : ℂ => (ρ : ℂ) * z) (ρ : ℂ) 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_mul (ρ : ℂ)
          have hmul0 : (fun z : ℂ => (ρ : ℂ) * z) 0 = 0 := by simp
          have hinner := (hmul0 ▸ hψTd).comp (0 : ℂ) hmul_d
          have hφd := ((hφ_diff k).differentiableAt ((hV_open k).mem_nhds (hmK ⟨0, mem_closedBall_self hρ0.le, hψT0⟩))).hasDerivAt
          have hψT_0 : (ψT ∘ fun z : ℂ => (ρ : ℂ) * z) 0 = y₀ := by simp [hψT0]
          have houter := (hψT_0 ▸ hφd).comp (0 : ℂ) hinner
          change deriv h 0 = _
          rw [show deriv h 0 = deriv (φ k) y₀ * ((RT : ℂ) * (ρ : ℂ)) from by simpa [h, Function.comp_def, hψT0] using houter.deriv, hdφ,
            Complex.ofReal_div, Complex.ofReal_mul]
          ring
        rw [hdh0, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (mul_nonneg hρ0.le hRT_pos.le) (hR_pos k).le),
          div_le_one (hR_pos k)] at hsch
        exact hsch
      exact ge_of_tendsto hR_sub hev_le
    have hR_inf_eq : R_inf = RT := le_antisymm hR_inf_le hRT_le
    exact ⟨τ, hτ_mono, hR_inf_eq ▸ hR_sub⟩
  -- Subsequence convergence to the same limit `RT` forces full-sequence convergence `R → RT`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push_neg at hnot
  let bad : ℕ → ℕ := Nat.rec (hnot 0).choose (fun _ prev => (hnot (prev + 1)).choose)
  have hbad_strict : StrictMono bad := strictMono_nat_of_lt_succ fun n => by
    change bad n < (hnot (bad n + 1)).choose
    have := (hnot (bad n + 1)).choose_spec.1; omega
  have hbad_ge : ∀ n, ε ≤ dist (R (bad n)) RT := fun n => by
    cases n with
    | zero => exact (hnot 0).choose_spec.2
    | succ m => exact (hnot (bad m + 1)).choose_spec.2
  obtain ⟨τ, _, hlim⟩ := hsub_to_RT bad hbad_strict
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  exact not_lt_of_ge (hbad_ge (τ M)) (hM M le_rfl)

/-! ### Part 4: Theorem 1.2 Step 1 — Harmonic Mean-Square Expansion & Gradient Lower Bound -/

/-- **Harmonic Mean-Square Gradient Lower Bound (Theorem 1.2 Step 1, line 701):**
    If `L : ℂ → ℂ` is holomorphic on `ball 0 R` (`R > 0`) with `L 0 = 0`, and for every small
    `t ∈ (0, R)` the disc average `(π t²)⁻¹ ∫_{ball 0 t} (Re (L z))² dA ≥ t² / 4`, then
    **`1 ≤ ‖deriv L 0‖`**! -/
theorem norm_deriv_ge_one_of_harmonic_avg_sq_ge {R : ℝ} (hR : 0 < R)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 R)) (hL0 : L 0 = 0)
    (havg : ∀ t : ℝ, 0 < t → t < R →
      t ^ 2 / 4 ≤ (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) t, ((L z).re) ^ 2) :
    1 ≤ ‖deriv L 0‖ := by
  -- Quadratic remainder `‖L z - deriv L 0 * z‖ ≤ C * ‖z‖ ^ 2` on `closedBall 0 (R / 2)`!
  have hL_an : AnalyticOnNhd ℂ L (Metric.ball 0 R) := hL.analyticOnNhd isOpen_ball
  obtain ⟨wM, _, hwM⟩ := (isCompact_closedBall (0 : ℂ) (R / 2)).exists_isMaxOn
    (nonempty_closedBall.mpr (half_pos hR).le)
    (continuous_norm.comp_continuousOn (hL_an.deriv.deriv.continuousOn.mono (closedBall_subset_ball (half_lt_self hR))))
  let C : ℝ := ‖deriv (deriv L) wM‖
  have hC0 : 0 ≤ C := norm_nonneg _
  have hrem : ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖L z - deriv L 0 * z‖ ≤ C * ‖z‖ ^ 2 := by
    -- Scale `h(u) := L ((R / 2) * u)` on `ball 0 1`? Or just 2-step FTC directly!
    let r : ℂ → ℂ := fun z => L z - deriv L 0 * z
    have hr_an : AnalyticOnNhd ℂ r (Metric.ball 0 R) :=
      hL_an.sub (analyticOnNhd_const.mul analyticOnNhd_id)
    have hr0 : r 0 = 0 := by simp [r, hL0]
    have hdr0 : deriv r 0 = 0 := by
      have h1 := (hL.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
      have h2 : HasDerivAt (fun z : ℂ => deriv L 0 * z) (deriv L 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (deriv L 0)
      simpa [r, Pi.sub_def] using (h1.sub h2).deriv
    have hd2r : ∀ w ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖deriv (deriv r) w‖ ≤ C := fun w hw => by
      have hev : deriv r =ᶠ[𝓝 w] fun u => deriv L u - deriv L 0 := by
        filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hR) hw)] with u hu
        have h1 := (hL.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
        have h2 : HasDerivAt (fun x : ℂ => deriv L 0 * x) (deriv L 0) u := by
          simpa using (hasDerivAt_id u).const_mul (deriv L 0)
        simpa [r, Pi.sub_def] using (h1.sub h2).deriv
      rw [hev.deriv_eq, deriv_sub_const]; exact hwM hw
    have hdr_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖deriv r z‖ ≤ C * ‖z‖ := by
      intro z hz
      have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (s : ℂ) * z ∈ Metric.closedBall (0 : ℂ) (R / 2) := fun s hs => by
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z, hs.2]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => deriv r ((u : ℂ) * z)) (deriv (deriv r) ((s : ℂ) * z) * z) s := fun s hs => by
        have h1 := (hr_an.deriv _ (closedBall_subset_ball (half_lt_self hR) (hseg s hs))).differentiableAt.hasDerivAt
        have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
        simpa [Function.comp_def] using h1.comp s h2
      have hcont : ContinuousOn (fun s : ℝ => deriv (deriv r) ((s : ℂ) * z) * z) (Set.Icc 0 1) :=
        ((hr_an.deriv.deriv.continuousOn.mono (closedBall_subset_ball (half_lt_self hR))).comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
          (fun s hs => hseg s (by rw [Set.uIcc_of_le zero_le_one]; exact hs))).mul continuousOn_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc zero_le_one)
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hdr0, sub_zero] at hftc
      rw [← hftc]
      have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖deriv (deriv r) ((s : ℂ) * z) * z‖ ≤ C * ‖z‖ := fun s hs => by
        rw [Set.uIoc_of_le zero_le_one] at hs; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hd2r _ (hseg s (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hs.1.le, hs.2⟩))) (norm_nonneg z)
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
    intro z hz
    have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (s : ℂ) * z ∈ Metric.closedBall (0 : ℂ) (R / 2) := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z, hs.2]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => r ((u : ℂ) * z)) (deriv r ((s : ℂ) * z) * z) s := fun s hs => by
      have h1 := (hr_an _ (closedBall_subset_ball (half_lt_self hR) (hseg s hs))).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
      simpa [Function.comp_def] using h1.comp s h2
    have hcont : ContinuousOn (fun s : ℝ => deriv r ((s : ℂ) * z) * z) (Set.Icc 0 1) :=
      ((hr_an.deriv.continuousOn.mono (closedBall_subset_ball (half_lt_self hR))).comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        (fun s hs => hseg s (by rw [Set.uIcc_of_le zero_le_one]; exact hs))).mul continuousOn_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc zero_le_one)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hr0, sub_zero] at hftc
    change ‖r z‖ ≤ C * ‖z‖ ^ 2
    rw [← hftc]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖deriv r ((s : ℂ) * z) * z‖ ≤ C * ‖z‖ ^ 2 := fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs; rw [norm_mul]
      have h1 := hdr_bd _ (hseg s (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hs.1.le, hs.2⟩))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le] at h1
      calc ‖deriv r ((s : ℂ) * z)‖ * ‖z‖ ≤ (C * (s * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg z)
        _ = s * (C * ‖z‖ ^ 2) := by ring
        _ ≤ 1 * (C * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hs.2 (by positivity)
        _ = C * ‖z‖ ^ 2 := one_mul _
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- On `ball 0 t` (`0 < t ≤ R / 2`), `((L z).re)² ≤ ((deriv L 0 * z).re)² + (2 ‖deriv L 0‖ C t³ + C² t⁴)`!
  -- And exact polar integral `∫_{ball 0 t} ((deriv L 0 * z).re)² dA = π ‖deriv L 0‖² t⁴ / 4`!
  set a : ℂ := deriv L 0
  have hlin_int : ∀ t : ℝ, 0 < t →
      (∫ z in Metric.ball (0 : ℂ) t, ((a * z).re) ^ 2) = Real.pi * ‖a‖ ^ 2 * t ^ 4 / 4 := by
    intro t ht
    rw [← integral_indicator isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm]
    have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    have hpc : Continuous Complex.polarCoord.symm := by
      have : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
          fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) := by
        ext ⟨ρ, θ⟩; simp [Complex.polarCoord_symm_apply]
      rw [this]; fun_prop
    have hint_box : IntegrableOn (fun p : ℝ × ℝ => p.1 * ((a * Complex.polarCoord.symm p).re) ^ 2)
        (Set.Ioo 0 t ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
      have hcomp : IsCompact (Set.Icc 0 t ×ˢ Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
      exact ((continuous_fst.mul ((Complex.continuous_re.comp (continuous_const.mul hpc)).pow 2)).continuousOn.integrableOn_compact hcomp).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • (Metric.ball (0 : ℂ) t).indicator (fun z => ((a * z).re) ^ 2) (Complex.polarCoord.symm p) =
        ∫ p in Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 * ((a * Complex.polarCoord.symm p).re) ^ 2 := by
      rw [← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ⟨ρ, θ⟩ => ?_)
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · by_cases hρ0 : 0 < ρ
        · by_cases hρt : ρ < t
          · have hmem1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
            have hmem2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρt⟩, hθ⟩
            have hball : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) t := by
              rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρt
            rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, Set.indicator_of_mem hball, smul_eq_mul]
          · have hmem1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
            have hmem2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρt h.1.2
            have hball : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) t := by
              rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρt
            rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2, Set.indicator_of_notMem hball, smul_zero]
        · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1
          have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1.1
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
        have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [htarget, hcongr, Measure.volume_eq_prod, setIntegral_prod _ hint_box]
    have hinner : ∀ ρ : ℝ, (∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ * ((a * Complex.polarCoord.symm (ρ, θ)).re) ^ 2) =
        Real.pi * ‖a‖ ^ 2 * ρ ^ 3 := by
      intro ρ
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hpt : ∀ θ : ℝ, ρ * ((a * Complex.polarCoord.symm (ρ, θ)).re) ^ 2 =
          ρ ^ 3 * (a.re ^ 2 * Real.cos θ ^ 2 - 2 * a.re * a.im * (Real.cos θ * Real.sin θ) + a.im ^ 2 * Real.sin θ ^ 2) := by
        intro θ
        simp only [Complex.polarCoord_symm_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_mul, sub_zero, add_zero]
        ring
      simp_rw [hpt, intervalIntegral.integral_const_mul]
      have hcos2 : (∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2) = Real.pi := by
        have h1 : ∀ θ : ℝ, Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := fun θ => by
          rw [Real.cos_two_mul]; ring
        simp_rw [h1]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun θ : ℝ => θ / 2 + Real.sin (2 * θ) / 4) (f' := fun θ => (1 + Real.cos (2 * θ)) / 2)
          (fun θ _ => by
            have hd1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
            have hd2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * θ) / 2) θ := by
              have hmul : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
              exact (hmul.sin.div_const 4).congr_deriv (by ring)
            exact (hd1.add hd2).congr_deriv (by ring))
          ((by fun_prop : Continuous (fun θ : ℝ => (1 + Real.cos (2 * θ)) / 2)).intervalIntegrable (-Real.pi) Real.pi)
        rw [hftc]
        simp [Real.sin_neg, show 2 * Real.pi = (2 : ℕ) * Real.pi by norm_num, Real.sin_nat_mul_pi]; ring
      have hsin2 : (∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2) = Real.pi := by
        have h1 : ∀ θ : ℝ, Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := fun θ => by linarith [Real.sin_sq_add_cos_sq θ]
        simp_rw [h1]
        rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
          ((by fun_prop : Continuous (fun θ : ℝ => Real.cos θ ^ 2)).intervalIntegrable (-Real.pi) Real.pi),
          intervalIntegral.integral_const, smul_eq_mul, hcos2]; ring
      have hcs0 : (∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.sin θ) = 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun θ : ℝ => Real.sin θ ^ 2 / 2) (f' := fun θ => Real.cos θ * Real.sin θ)
          (fun θ _ => (((Real.hasDerivAt_sin θ).pow 2).div_const 2).congr_deriv (by ring))
          ((by fun_prop : Continuous (fun θ : ℝ => Real.cos θ * Real.sin θ)).intervalIntegrable (-Real.pi) Real.pi)
        rw [hftc]; simp [Real.sin_neg, Real.sin_pi]
      have hi1 : IntervalIntegrable (fun θ => a.re ^ 2 * Real.cos θ ^ 2) volume (-Real.pi) Real.pi :=
        (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ => 2 * a.re * a.im * (Real.cos θ * Real.sin θ)) volume (-Real.pi) Real.pi :=
        (continuous_const.mul (Real.continuous_cos.mul Real.continuous_sin)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun θ => a.im ^ 2 * Real.sin θ ^ 2) volume (-Real.pi) Real.pi :=
        (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hcos2, hcs0, hsin2]
      have ha2 : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      linear_combination Real.pi * ρ ^ 3 * ha2
    simp_rw [hinner]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_const_mul]
    have hpow3 : (∫ ρ in (0 : ℝ)..t, ρ ^ 3) = t ^ 4 / 4 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ρ : ℝ => ρ ^ 4 / 4) (f' := fun ρ => ρ ^ 3)
        (fun ρ _ => ((hasDerivAt_pow 4 ρ).div_const 4).congr_deriv (by ring))
        ((continuous_pow 3).intervalIntegrable 0 t)
      simpa using hftc
    rw [hpow3]; ring
  -- Compare with `havg t` for `0 < t ≤ R / 2` and let `t ↓ 0`!
  have hbd_t : ∀ t : ℝ, 0 < t → t < R / 2 →
      1 / 4 ≤ ‖a‖ ^ 2 / 4 + (2 * ‖a‖ * C * t + C ^ 2 * t ^ 2) := by
    intro t ht0 htR
    have h1 := havg t ht0 (lt_trans htR (half_lt_self hR))
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) t,
        ((L z).re) ^ 2 ≤ ((a * z).re) ^ 2 + (2 * ‖a‖ * C * t ^ 3 + C ^ 2 * t ^ 4) := by
      intro z hz
      have hzt : ‖z‖ ≤ t := (mem_ball_zero_iff.mp hz).le
      have hzcb : z ∈ Metric.closedBall (0 : ℂ) (R / 2) :=
        mem_closedBall_zero_iff.mpr (hzt.trans htR.le)
      have hr_z := hrem z hzcb
      have hdiff_re : |(L z).re - (a * z).re| ≤ C * t ^ 2 := by
        have h1' : |(L z - a * z).re| ≤ ‖L z - a * z‖ := Complex.abs_re_le_norm _
        rw [Complex.sub_re] at h1'
        exact h1'.trans (hr_z.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzt 2) hC0))
      have haz_re : |(a * z).re| ≤ ‖a‖ * t :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hzt (norm_nonneg a))
      have hsq : ((L z).re) ^ 2 - ((a * z).re) ^ 2 = ((L z).re - (a * z).re) * (2 * (a * z).re + ((L z).re - (a * z).re)) := by ring
      have habs_diff : |((L z).re) ^ 2 - ((a * z).re) ^ 2| ≤ C * t ^ 2 * (2 * ‖a‖ * t + C * t ^ 2) := by
        rw [hsq, abs_mul]
        refine mul_le_mul hdiff_re ?_ (abs_nonneg _) (by positivity)
        calc |2 * (a * z).re + ((L z).re - (a * z).re)|
            ≤ |2 * (a * z).re| + |(L z).re - (a * z).re| := abs_add_le _ _
          _ ≤ 2 * ‖a‖ * t + C * t ^ 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith [(abs_le.mp habs_diff).2]
    have hint1 : IntegrableOn (fun z => ((L z).re) ^ 2) (Metric.ball (0 : ℂ) t) volume :=
      ((Complex.continuous_re.comp_continuousOn (hL.continuousOn.mono (closedBall_subset_ball (lt_trans htR (half_lt_self hR))))).pow 2).integrableOn_compact
        (isCompact_closedBall 0 t) |>.mono_set ball_subset_closedBall
    have hint2 : IntegrableOn (fun z => ((a * z).re) ^ 2) (Metric.ball (0 : ℂ) t) volume :=
      ((Complex.continuous_re.comp (continuous_const.mul continuous_id)).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 t) |>.mono_set ball_subset_closedBall
    have hint3 : IntegrableOn (fun _ : ℂ => 2 * ‖a‖ * C * t ^ 3 + C ^ 2 * t ^ 4) (Metric.ball (0 : ℂ) t) volume :=
      integrableOn_const (by rw [Complex.volume_ball]; exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne)
    have hmono := setIntegral_mono_on hint1 (hint2.add hint3) isOpen_ball.measurableSet hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hint2 hint3, hlin_int t ht0, setIntegral_const, smul_eq_mul] at hmono
    have hvol : (volume.real (Metric.ball (0 : ℂ) t)) = Real.pi * t ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal ht0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
    rw [hvol] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (by positivity : 0 ≤ Real.pi * t ^ 2))
    have hcomb := h1.trans hmul
    have hdiv : (Real.pi * t ^ 2)⁻¹ * (Real.pi * ‖a‖ ^ 2 * t ^ 4 / 4 + Real.pi * t ^ 2 * (2 * ‖a‖ * C * t ^ 3 + C ^ 2 * t ^ 4)) =
        t ^ 2 * (‖a‖ ^ 2 / 4 + (2 * ‖a‖ * C * t + C ^ 2 * t ^ 2)) := by
      field_simp [Real.pi_pos.ne', ht0.ne']
    rw [hdiv] at hcomb
    have hstep : t ^ 2 * (1 / 4) ≤ t ^ 2 * (‖a‖ ^ 2 / 4 + (2 * ‖a‖ * C * t + C ^ 2 * t ^ 2)) := by linarith
    exact le_of_mul_le_mul_left hstep (sq_pos_of_pos ht0)
  have hlim : Tendsto (fun t : ℝ => ‖a‖ ^ 2 / 4 + (2 * ‖a‖ * C * t + C ^ 2 * t ^ 2))
      (𝓝[>] 0) (𝓝 (‖a‖ ^ 2 / 4)) := by
    have hc : Continuous (fun t : ℝ => ‖a‖ ^ 2 / 4 + (2 * ‖a‖ * C * t + C ^ 2 * t ^ 2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsq_ge : 1 / 4 ≤ ‖a‖ ^ 2 / 4 :=
    ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos hR)) fun t ht => hbd_t t ht.1 ht.2)
  nlinarith [norm_nonneg a]

/-! ### Part 5: Cauchy Iterated-Derivative Local Uniform Convergence & Hurwitz `minCritRadius → ∞` -/

/-- **Cauchy Iterated-Derivative Local Uniform Convergence (Theorem 1.2(a)):**
    If entire functions `G_k : ℂ → ℂ` converge locally uniformly on `ℂ` to `0`, then for EVERY
    derivative order `m : ℕ` and every compact `K ⊆ ℂ`, `iteratedDeriv m (G k) → 0` uniformly on `K`! -/
theorem tendsto_iteratedDeriv_zero_of_locallyUniform
    (G : ℕ → ℂ → ℂ) (hG_diff : ∀ k, Differentiable ℂ (G k))
    (hlim : TendstoLocallyUniformly G (fun _ => (0 : ℂ)) atTop) :
    ∀ (m : ℕ) (K : Set ℂ), IsCompact K → ∀ ε > 0,
      ∀ᶠ k in atTop, ∀ z ∈ K, ‖iteratedDeriv m (G k) z‖ < ε := by
  intro m
  induction m with
  | zero =>
    intro K hKcomp ε hε
    have hunif := tendstoLocallyUniformly_iff_forall_isCompact.mp hlim K hKcomp
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with k hk z hz
    simpa [iteratedDeriv_zero, dist_zero_left] using hk z hz
  | succ m ih =>
    intro K hKcomp ε hε
    -- On the 1-thickening `K₁ := closedBall 0 (R + 1)` containing `ball z 1` for every `z ∈ K`,
    -- Cauchy's estimate gives `‖deriv (iteratedDeriv m (G k)) z‖ ≤ sup_{w ∈ K₁} ‖iteratedDeriv m (G k) w‖`!
    obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
    let K₁ : Set ℂ := Metric.closedBall (0 : ℂ) (max R 0 + 1)
    have hK₁_comp : IsCompact K₁ := isCompact_closedBall _ _
    filter_upwards [ih K₁ hK₁_comp (ε / 2) (half_pos hε)] with k hk z hz
    rw [iteratedDeriv_succ]
    have hdiff_m : Differentiable ℂ (iteratedDeriv m (G k)) := by
      have hall : ∀ n : ℕ, Differentiable ℂ (iteratedDeriv n (G k)) := by
        intro n; induction n with
        | zero => simpa using hG_diff k
        | succ n ih =>
          rw [iteratedDeriv_succ]
          exact differentiableOn_univ.mp (ih.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn
      exact hall m
    have hsph_bd : ∀ w ∈ Metric.sphere z 1, ‖iteratedDeriv m (G k) w‖ ≤ ε / 2 := fun w hw => by
      have hwK₁ : w ∈ K₁ := by
        rw [mem_closedBall_zero_iff]
        have hzw : ‖w - z‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hw
        have hzR : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 0)
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ max R 0 + 1 := by linarith
      exact (hk w hwK₁).le
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      (hdiff_m.diffContOnCl (s := Metric.ball z 1)) hsph_bd
    rw [div_one] at hcauchy
    linarith

/-- **Hurwitz Divergence of `minCritRadius` (Theorem 1.2(a) end):**
    If normalized polynomials `P_d` of degree `d ≥ 2` and unit-modulus targets `A_d` satisfy
    `P_d'(z) - exp(-z / A_d) → 0` locally uniformly on `ℂ`, then `minCritRadius (P_d) → ∞`! -/
theorem minCritRadius_tendsto_atTop_of_deriv_exp
    (P : ℕ → ℂ[X]) (A : ℕ → ℂ)
    (hnorm : ∀ d, 2 ≤ d → IsNormalized d (P d))
    (hA : ∀ d, 2 ≤ d → ‖A d‖ = 1)
    (hderiv_lim : ∀ (K : Set ℂ), IsCompact K → ∀ ε > 0, ∀ᶠ d in atTop, ∀ z ∈ K,
      ‖(P d).derivative.eval z - Complex.exp (-z / A d)‖ < ε) :
    Tendsto (fun d : ℕ => minCritRadius (P d)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  let R' : ℝ := max R 0
  let ε : ℝ := Real.exp (-R') / 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [Filter.eventually_ge_atTop 2,
    hderiv_lim (Metric.closedBall (0 : ℂ) R') (isCompact_closedBall 0 R') ε hε_pos] with d hd hclose
  -- Every critical point `c` of `P d` has `‖c‖ > R' ≥ R`!
  have hcrit_gt : ∀ c ∈ criticalPoints (P d), R ≤ ‖c‖ := by
    intro c hc
    by_contra hlt; push_neg at hlt
    have hc_cb : c ∈ Metric.closedBall (0 : ℂ) R' :=
      mem_closedBall_zero_iff.mpr (lt_of_lt_of_le hlt (le_max_left R 0)).le
    have h1 := hclose c hc_cb
    change (P d).derivative.eval c = 0 at hc
    rw [hc, zero_sub, norm_neg, Complex.norm_exp] at h1
    have hre_ge : -R' ≤ (-c / A d).re := by
      have habs := Complex.abs_re_le_norm (-c / A d)
      rw [norm_div, norm_neg, hA d hd, div_one] at habs
      have hcR' : ‖c‖ ≤ R' := mem_closedBall_zero_iff.mp hc_cb
      linarith [(abs_le.mp habs).1]
    have hexp_ge : Real.exp (-R') ≤ Real.exp ((-c / A d).re) := Real.exp_le_exp.mpr hre_ge
    dsimp [ε] at h1
    linarith [Real.exp_pos (-R')]
  have hne_crit : (criticalPoints (P d)).Nonempty := by
    rw [criticalPoints_eq_coe_finset hd (hnorm d hd).1]
    exact Finset.coe_nonempty.mpr (criticalPointFinset_nonempty hd (hnorm d hd).1)
  exact le_csInf (hne_crit.image _) (by rintro _ ⟨c, hc, rfl⟩; exact hcrit_gt c hc)

end DualSmale.Proofs
end
end